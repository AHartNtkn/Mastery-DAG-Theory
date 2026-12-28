import InkExecution

/-! Applicability of a learned procedure at a reachable call. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits} {memory : Memory limits}

def State.withSuffix (suffix : List (Frame limits)) (state : State limits) : State limits :=
  { state with stack := state.stack ++ suffix }

def Interval.withSuspended (count : Nat) (interval : Interval) : Interval :=
  { interval with slots := interval.slots + count }

namespace Applicability

variable (suffix : List (Frame limits))

@[simp] theorem physical_append (stack : List (Frame limits)) (ticks slots marks : Nat) :
    physical (stack ++ suffix) ticks slots marks =
      (physical stack ticks slots marks).withSuspended suffix.length := by
  simp [physical, Interval.withSuspended, Nat.add_left_comm, Nat.add_comm]

@[simp] theorem readMoment_withSuspended (facts : Observation limits)
    (selected : Consequence limits) (count : Nat) (interval : Interval) :
    readMoment memory facts selected (interval.withSuspended count) =
      (readMoment memory facts selected interval).withSuspended count := rfl

@[simp] theorem take_append (board : Board limits) (stack : List (Frame limits))
    (selected : Consequence limits) :
    State.take board (stack ++ suffix) selected = (State.take board stack selected).withSuffix suffix := by
  cases selected <;> rfl

theorem finishDeposit_append (board : Board limits) (stack : List (Frame limits))
    (target : Offset limits) (glyph : Glyph limits) (rest : Term limits) (ticks slots : Nat) :
    finishDeposit board (stack ++ suffix) target glyph rest ticks slots =
      ((finishDeposit board stack target glyph rest ticks slots).1.withSuspended suffix.length,
       (finishDeposit board stack target glyph rest ticks slots).2.withSuffix suffix) := by
  cases outcome : depositAt target glyph board <;> simp [finishDeposit, outcome, State.withSuffix]

theorem lookupResult_append (recollection : Recollection limits) (rest : Term limits)
    (board : Board limits) (stack : List (Frame limits)) :
    lookupResult memory recollection rest board (stack ++ suffix) =
      ((lookupResult memory recollection rest board stack).1.withSuspended suffix.length,
       (lookupResult memory recollection rest board stack).2.withSuffix suffix) := by
  cases result : lookupResponse recollection rest board <;>
    cases empty : recollection.inputs.isEmpty <;>
    simp [lookupResult, result, empty, finishDeposit_append]

theorem recallResult_append (field : Field limits) (board : Board limits)
    (stack : List (Frame limits)) (selected : Consequence limits) :
    recallResult memory field board (stack ++ suffix) selected =
      ((recallResult memory field board stack selected).1.withSuspended suffix.length,
       (recallResult memory field board stack selected).2.withSuffix suffix) := by
  cases selected <;> simp [recallResult, finishDeposit_append]

variable {state next : State limits} {interval : Interval}

/-- A caller's suspended frames increase load without changing a callee's transitions. -/
theorem step_withSuffix (stepped : Step memory state interval next) :
    Step memory (state.withSuffix suffix) (interval.withSuspended suffix.length) (next.withSuffix suffix) := by
  cases stepped with
  | move board stack step rest =>
    simpa [State.withSuffix] using Step.move (memory := memory) board (stack ++ suffix) step rest
  | decline board stack =>
    simpa [State.withSuffix] using Step.decline (memory := memory) board (stack ++ suffix)
  | lookup board stack recollection rest =>
    simpa [State.withSuffix, lookupResult_append] using
      Step.lookup (memory := memory) board (stack ++ suffix) recollection rest
  | deposit board stack target glyph rest =>
    simpa [State.withSuffix, finishDeposit_append] using
      Step.deposit (memory := memory) board (stack ++ suffix) target glyph rest
  | occupied board stack offset rest =>
    simpa [State.withSuffix] using Step.occupied (memory := memory) board (stack ++ suffix) offset rest
  | branch board stack field cases arms =>
    simpa [State.withSuffix] using Step.branch (memory := memory) board (stack ++ suffix) field cases arms
  | sweep board stack sensor body rest =>
    simpa [State.withSuffix] using Step.sweep (memory := memory) board (stack ++ suffix) sensor body rest
  | call board stack target onSuccess onDecline learned =>
    simpa [State.withSuffix] using Step.call board (stack ++ suffix) target onSuccess onDecline learned
  | resumeCall board stack onSuccess onDecline accepted =>
    rw [← physical_append]
    exact Step.resumeCall (memory := memory) board (stack ++ suffix) onSuccess onDecline accepted
  | resumeSweep board stack sensor body rest accepted =>
    rw [← physical_append]
    exact Step.resumeSweep (memory := memory) board (stack ++ suffix) sensor body rest accepted
  | «recall» board stack field selected available =>
    simpa [State.withSuffix, recallResult_append] using
      Step.recall board (stack ++ suffix) field selected available
  | recallMiss board stack field missing =>
    simpa [State.withSuffix, recallResult_append] using
      Step.recallMiss board (stack ++ suffix) field missing

/-- Stack extension preserves the entire trace, including every interference profile. -/
theorem run_withSuffix {trace : Trace} (ran : Run memory state trace next) :
    Run memory (state.withSuffix suffix) (trace.map (Interval.withSuspended suffix.length))
      (next.withSuffix suffix) := by
  induction ran with
  | refl state => exact .refl _
  | step head _ extended => exact .step (step_withSuffix suffix head) extended

def IsReply (state : State limits) : Prop :=
  ∃ board accepted, state = State.returned board accepted

/-- Until the callee replies, a transition above a suffix is a callee transition. -/
theorem step_of_withSuffix {source : State limits} (stepped : Step memory source interval next) :
    ∀ localState, source = localState.withSuffix suffix → ¬ IsReply localState →
      ∃ localInterval localNext, Step memory localState localInterval localNext ∧
        interval = localInterval.withSuspended suffix.length ∧ next = localNext.withSuffix suffix := by
  intro localState aligned notReply
  obtain ⟨localBoard, current, localStack⟩ := localState
  cases stepped with
  | move board stack step rest =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.move _ localStack step rest, ?_, ?_⟩ <;>
      simp [State.withSuffix]
  | decline board stack  =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.decline _ localStack , ?_, ?_⟩ <;>
      simp [State.withSuffix]
  | lookup board stack recollection rest =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.lookup _ localStack recollection rest, ?_, ?_⟩ <;>
      simp [State.withSuffix, lookupResult_append]
  | deposit board stack target glyph rest =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.deposit _ localStack target glyph rest, ?_, ?_⟩ <;>
      simp [State.withSuffix, finishDeposit_append]
  | occupied board stack offset rest =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.occupied _ localStack offset rest, ?_, ?_⟩ <;>
      simp [State.withSuffix]
  | branch board stack field cases arms =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.branch _ localStack field cases arms, ?_, ?_⟩ <;>
      simp [State.withSuffix]
  | sweep board stack sensor body rest =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.sweep _ localStack sensor body rest, ?_, ?_⟩ <;>
      simp [State.withSuffix]
  | call board stack target onSuccess onDecline learned =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.call _ localStack target onSuccess onDecline learned, ?_, ?_⟩ <;>
      simp [State.withSuffix]
  | resumeCall board stack onSuccess onDecline accepted =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    cases localStack with
    | nil => exact (notReply ⟨_, _, rfl⟩).elim
    | cons localFrame localStack =>
      simp only [List.cons_append, List.cons.injEq] at frames
      obtain ⟨rfl, rfl⟩ := frames
      refine ⟨_, _, Step.resumeCall _ localStack onSuccess onDecline accepted, ?_, rfl⟩
      exact physical_append suffix (_ :: localStack) 1 0 0
  | resumeSweep board stack sensor body rest accepted =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    cases localStack with
    | nil => exact (notReply ⟨_, _, rfl⟩).elim
    | cons localFrame localStack =>
      simp only [List.cons_append, List.cons.injEq] at frames
      obtain ⟨rfl, rfl⟩ := frames
      refine ⟨_, _, Step.resumeSweep _ localStack sensor body rest accepted, ?_, rfl⟩
      exact physical_append suffix (_ :: localStack) 1 0 0
  | «recall» board stack field selected available =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.recall _ localStack field selected available, ?_, ?_⟩ <;>
      simp [State.withSuffix, recallResult_append]
  | recallMiss board stack field missing =>
    simp only [State.withSuffix, State.mk.injEq] at aligned
    obtain ⟨rfl, rfl, frames⟩ := aligned
    subst stack
    refine ⟨_, _, Step.recallMiss _ localStack field missing, ?_, ?_⟩ <;>
      simp [State.withSuffix, recallResult_append]
/-- The callee's local execution admits no infinite path and every maximal path replies. -/
def Returns (memory : Memory limits) (start : State limits)
    (passed : Trace → Board limits → Bool → Prop) : Prop :=
  Acc (fun next current => ∃ interval, Step memory current interval next) start ∧
    ∀ {trace state}, Run memory start trace state →
      (∀ interval next, ¬ Step memory state interval next) →
      ∃ board accepted, state = State.returned board accepted ∧ passed trace board accepted

theorem Finishes.accessible {state : State limits} (finished : Finishes memory state) :
    Acc (fun next current => ∃ interval, Step memory current interval next) state := by
  induction finished with
  | submit board =>
    exact .intro _ (fun _ ⟨_, stepped⟩ => (Step.not_returned stepped).elim)
  | advance _ _ inductionHypothesis =>
    exact .intro _ (fun _ ⟨_, stepped⟩ => inductionHypothesis stepped)

theorem returns_of_finishes {state : State limits} {passed : Trace → Board limits → Bool → Prop}
    (finished : Finishes memory state)
    (checked : ∀ {trace board}, Run memory state trace (State.returned board true) →
      passed trace board true) : Returns memory state passed := by
  refine ⟨Finishes.accessible finished, ?_⟩
  intro trace output ran terminal
  obtain ⟨board, rfl⟩ := finished.maximal_submits ran terminal
  exact ⟨board, true, rfl, checked ran⟩

theorem Run.append {start middle output : State limits} {prior tail : Trace}
    (first : Run memory start prior middle) (second : Run memory middle tail output) :
    Run memory start (prior ++ tail) output := by
  induction first with
  | refl _ => exact second
  | step head _ ih => exact .step head (ih second)

/-- The callee is run above the real caller stack, until its reply selects the real continuation. -/
theorem finishes_with_resume (stack : List (Frame limits)) (onSuccess onDecline : Term limits)
    {start : State limits} {passed : Trace → Board limits → Bool → Prop}
    (returns : Returns memory start passed)
    (resumes : ∀ trace board accepted, passed trace board accepted →
      Finishes memory ⟨board, enter (if accepted then onSuccess else onDecline), stack⟩) :
    Finishes memory (start.withSuffix (.call onSuccess onDecline :: stack)) := by
  classical
  let suffix := Frame.call onSuccess onDecline :: stack
  have go : ∀ current, Acc (fun next current => ∃ interval, Step memory current interval next) current →
      ∀ prior, Run memory start prior current → Finishes memory (current.withSuffix suffix) := by
    intro current acc
    induction acc with
    | intro current _ inductionHypothesis =>
      intro prior reached
      by_cases enabled : ∃ interval output, Step memory current interval output
      · obtain ⟨interval, output, stepped⟩ := enabled
        refine .advance ⟨_, _, step_withSuffix suffix stepped⟩ ?_
        intro actualInterval actualNext actual
        have notReply : ¬ IsReply current := by
          rintro ⟨board, accepted, rfl⟩
          exact Step.not_returned stepped
        obtain ⟨paid, localNext, localStep, _, rfl⟩ :=
          step_of_withSuffix suffix actual current rfl notReply
        exact inductionHypothesis localNext ⟨paid, localStep⟩ (prior ++ [paid])
          (Run.append reached (.step localStep (.refl _)))
      · obtain ⟨board, accepted, rfl, checked⟩ :=
          returns.2 reached (fun interval output stepped => enabled ⟨interval, output, stepped⟩)
        change Finishes memory ⟨board, .reply accepted, .call onSuccess onDecline :: stack⟩
        refine .advance ⟨_, _, Step.resumeCall board stack onSuccess onDecline accepted⟩ ?_
        intro actualInterval actualNext actual
        cases actual
        exact resumes prior board accepted checked
  exact go start returns.1 [] (.refl _)

/-- A completed call's actual trace splits at its first callee reply. -/
theorem split_resume {stack : List (Frame limits)} {success onDecline : Term limits}
    {source final : State limits} {trace : Trace} (ran : Run memory source trace final)
    (unstacked : final.stack = []) :
    ∀ localStart, source = localStart.withSuffix (.call success onDecline :: stack) →
      ∃ calleeTrace board accepted tail,
        Run memory localStart calleeTrace (State.returned board accepted) ∧
        Run memory ⟨board, enter (if accepted then success else onDecline), stack⟩ tail final ∧
        trace = calleeTrace.map (Interval.withSuspended (Frame.call success onDecline :: stack).length) ++
          physical (.call success onDecline :: stack) 1 0 0 :: tail := by
  classical
  induction ran with
  | refl source =>
    intro localStart aligned
    rw [aligned] at unstacked
    simp [State.withSuffix] at unstacked
  | step head remaining ih =>
    intro localStart aligned
    by_cases replied : IsReply localStart
    · obtain ⟨board, accepted, rfl⟩ := replied
      rw [aligned] at head
      change Step memory ⟨board, .reply accepted, .call success onDecline :: stack⟩ _ _ at head
      cases head
      exact ⟨[], board, accepted, _, .refl _, remaining, rfl⟩
    · obtain ⟨paid, next, stepped, paidAligned, nextAligned⟩ :=
        step_of_withSuffix (.call success onDecline :: stack) head localStart aligned replied
      obtain ⟨calleeTrace, board, accepted, tail, called, resumed, equalTrace⟩ := ih unstacked next nextAligned
      exact ⟨paid :: calleeTrace, board, accepted, tail, .step stepped called, resumed,
        by simp [paidAligned, equalTrace]⟩

/-- On each admitted input, certify any reached invocation by checking every local
reply and its actual caller continuation. The task sees the complete paid trace. -/
theorem applicable_at_reachable_calls (target : Term limits)
    (admitted : Board limits → Prop)
    (passed : Board limits → Trace → Board limits → Bool → Prop)
    (task : Board limits → Board limits → Trace → Prop)
    (callee : ∀ input, admitted input → ∀ entry, entry ∈ memory.procedures →
      memory.entry = some entry → ∀ prior board stack success onDecline,
      Run memory (State.start entry input) prior ⟨board, .enter (.call target success onDecline), stack⟩ →
      Returns memory (State.start target board) (passed board))
    {input board : Board limits} {entry success onDecline : Term limits}
    {stack : List (Frame limits)} {prior : Trace}
    (allowed : admitted input) (entryKnown : entry ∈ memory.procedures)
    (linked : memory.entry = some entry) (learned : target ∈ memory.procedures)
    (reached : Run memory (State.start entry input) prior
      ⟨board, .enter (.call target success onDecline), stack⟩)
    (caller : ∀ calleeTrace output accepted, passed board calleeTrace output accepted →
      Finishes memory ⟨output, enter (if accepted then success else onDecline), stack⟩ ∧
      ∀ tail final, Run memory ⟨output, enter (if accepted then success else onDecline), stack⟩
        tail (State.returned final true) →
        task input final (prior ++ [physical stack 1 1 0] ++
          calleeTrace.map (Interval.withSuspended (Frame.call success onDecline :: stack).length) ++
          [physical (.call success onDecline :: stack) 1 0 0] ++ tail)) :
    Finishes memory ⟨board, .enter (.call target success onDecline), stack⟩ ∧
      ∀ trace final, Run memory ⟨board, .enter (.call target success onDecline), stack⟩
        trace (State.returned final true) → task input final (prior ++ trace) := by
  have returns := callee input allowed entry entryKnown linked prior board stack success onDecline reached
  constructor
  · refine .advance ⟨_, _, Step.call board stack target success onDecline learned⟩ ?_
    intro interval next stepped
    cases stepped
    exact finishes_with_resume stack success onDecline returns
      (fun trace output accepted checked => (caller trace output accepted checked).1)
  · intro trace final ran
    cases ran with
    | step transfer body =>
      cases transfer
      obtain ⟨calleeTrace, output, accepted, tail, called, resumed, rfl⟩ :=
        split_resume body rfl (State.start target board) rfl
      obtain ⟨actualBoard, actualAccepted, returned, checked⟩ :=
        returns.2 called (fun _ _ => Step.not_returned)
      cases returned
      simpa [List.append_assoc] using (caller calleeTrace output accepted checked).2 tail final resumed

end Applicability
end Ink.Control
