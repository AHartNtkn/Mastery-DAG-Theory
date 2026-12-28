import InkExecution

/-! Original Ink programs run with their original board effects in the paid controller. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits} {memory : Memory limits}

/-- The physical ticks, live slots and marks in a paid interval. -/
def Interval.physicalCharges (interval : Interval) : Nat × Nat × Nat :=
  (interval.ticks, interval.slots, interval.marks)

/-- The physical charges of a source moment with its caller's slots included. -/
def sourceCharges {Key : Type} (stackDepth : Nat) (moment : SkillModel.Moment Key) :
    Nat × Nat × Nat :=
  (moment.ticks, stackDepth + moment.shared, moment.marks)

private theorem sourceCharges_inside (stack : List (Frame limits)) (sensor : Sensor limits)
    (body : Code limits) (moments : SkillModel.Trace (Code limits)) :
    (Ink.inside sensor body moments).map (sourceCharges stack.length) =
      moments.map (sourceCharges (stack.length + 1)) := by
  simp [Ink.inside, SkillModel.suspend, List.map_map, Function.comp_def, sourceCharges, Nat.add_assoc]

/-- A run in which each successive interval and state is determined by the current state. -/
inductive UniqueRun (memory : Memory limits) : State limits → Trace → State limits → Prop where
  | refl (state) : UniqueRun memory state [] state
  | step {state next output interval tail}
      (head : Step memory state interval next)
      (unique : ∀ {other successor}, Step memory state other successor → other = interval ∧ successor = next)
      (rest : UniqueRun memory next tail output) :
      UniqueRun memory state (interval :: tail) output

variable {input output middle : State limits} {trace tail : Trace}

theorem UniqueRun.run (path : UniqueRun memory input trace output) : Run memory input trace output := by
  induction path with
  | refl state => exact .refl state
  | step head _ _ rest => exact .step head rest

theorem UniqueRun.append (path : UniqueRun memory input trace middle)
    (rest : UniqueRun memory middle tail output) : UniqueRun memory input (trace ++ tail) output := by
  induction path with
  | refl => exact rest
  | step head unique _ remaining => exact .step head unique (remaining rest)

theorem UniqueRun.finishes (path : UniqueRun memory input trace output)
    (finished : Finishes memory output) : Finishes memory input := by
  induction path with
  | refl => exact finished
  | step head unique _ rest =>
    refine .advance ⟨_, _, head⟩ ?_
    intro interval successor other
    rw [(unique other).2]
    exact rest finished

theorem UniqueRun.only_return {board returned : Board limits}
    (path : UniqueRun memory input trace output) (terminal : output = State.returned board true)
    (other : Run memory input tail (State.returned returned true)) :
    tail = trace ∧ returned = board := by
  induction path generalizing tail with
  | refl =>
    subst_vars
    cases other with
    | refl => exact ⟨rfl, rfl⟩
    | step head _ => exact (Step.not_returned head).elim
  | step head unique _ remaining =>
    cases other with
    | refl => exact (Step.not_returned head).elim
    | step first rest =>
      obtain ⟨rfl, rfl⟩ := unique first
      obtain ⟨rfl, rfl⟩ := remaining terminal rest
      exact ⟨rfl, rfl⟩

private theorem moveRun (board : Board limits) (stack : List (Frame limits))
    (step : UnitStep) (rest : Term limits) :
    UniqueRun memory ⟨board, enter (.move step rest), stack⟩
      [physical stack (Ink.walk (limits := limits)).ticks 0 0]
      ⟨{board with pos := shift board.pos step.val}, enter rest, stack⟩ := by
  refine .step (.move board stack step rest) ?_ (.refl _)
  intro _ _ next
  change Step memory ⟨board, .enter (.move step rest), stack⟩ _ _ at next
  cases next
  exact ⟨rfl, rfl⟩

private theorem inferRun (board updated : Board limits) (stack : List (Frame limits))
    (recollection : Recollection limits) (rest : Term limits) (filled : fill recollection board = some updated) :
    ∃ interval, UniqueRun memory ⟨board, enter (.inferAt recollection rest), stack⟩ [interval]
      ⟨updated, enter rest, stack⟩ ∧
      interval.physicalCharges = sourceCharges stack.length (Ink.lookup recollection) := by
  rw [fill_eq_resolved_deposit] at filled
  cases result : (recollection.inputs.mapM (sample board)).bind (answer recollection) with
  | none => simp [result] at filled
  | some glyph =>
    have deposited : depositAt recollection.target glyph board = some updated := by
      simpa [result] using filled
    cases empty : recollection.inputs with
    | nil =>
      have resolved : answer recollection [] = some glyph := by simpa [empty] using result
      simp only [enter, empty, List.isEmpty_nil, ite_true, resolved]
      have finished : (finishDeposit board stack recollection.target glyph rest 0 0).2 =
          ⟨updated, enter rest, stack⟩ := by simp [finishDeposit, deposited]
      change ∃ interval, UniqueRun memory ⟨board, .deposit recollection.target glyph rest, stack⟩ [interval]
        ⟨updated, enter rest, stack⟩ ∧
        interval.physicalCharges = sourceCharges stack.length (Ink.lookup recollection)
      rw [← finished]
      refine ⟨_, .step (.deposit board stack recollection.target glyph rest) ?_ (.refl _), ?_⟩
      · intro _ _ next
        cases next
        exact ⟨rfl, rfl⟩
      · simp [finishDeposit, deposited, Ink.lookup, empty, physical, Interval.physicalCharges, sourceCharges]
    | cons first remaining =>
      have finished : (lookupResult memory recollection rest board stack).2 =
          ⟨updated, enter rest, stack⟩ := by
        simp [lookupResult, lookupResponse, result, finishDeposit, deposited]
      simp only [enter, empty, List.isEmpty_cons, ite_false, Bool.false_eq_true]
      change ∃ interval, UniqueRun memory ⟨board, .enter (.inferAt recollection rest), stack⟩ [interval]
        ⟨updated, enter rest, stack⟩ ∧
        interval.physicalCharges = sourceCharges stack.length (Ink.lookup recollection)
      rw [← finished]
      refine ⟨_, .step (.lookup board stack recollection rest) ?_ (.refl _), ?_⟩
      · intro _ _ next
        cases next
        exact ⟨rfl, rfl⟩
      · simp only [lookupResult, lookupResponse, result, finishDeposit, deposited]
        simp [Ink.lookup, empty, readMoment, physical, Interval.physicalCharges, sourceCharges]

private theorem take_enter (board : Board limits) (stack : List (Frame limits)) (rest : Term limits) :
    State.take board stack (enter rest) = ⟨board, enter rest, stack⟩ := by
  cases rest <;> try rfl
  simp only [enter]
  split
  · split <;> rfl
  · rfl

private theorem requireRun (board : Board limits) (stack : List (Frame limits))
    (sensor : Sensor limits) (rest : Term limits) :
    ∃ interval, UniqueRun memory ⟨board, enter (Term.require sensor rest), stack⟩ [interval]
      ⟨board, if sees board sensor then enter rest else .reply false, stack⟩ ∧
      interval.physicalCharges = sourceCharges stack.length (Ink.probe sensor) := by
  cases sensor with
  | occupied offset =>
    have response : State.take board stack (occupiedResponse offset rest board) =
        ⟨board, if sees board (.occupied offset) then enter rest else .reply false, stack⟩ := by
      simp only [occupiedResponse, occupiedCase, sees]
      by_cases present : (sample board offset).isSome = true
      · simpa only [present, ite_true] using take_enter board stack rest
      · simp only [present]
        rfl
    rw [← response]
    refine ⟨_, .step (.occupied board stack offset rest) ?_ (.refl _), rfl⟩
    intro _ _ next
    change Step memory ⟨board, .enter (.occupied offset rest), stack⟩ _ _ at next
    cases next
    exact ⟨rfl, rfl⟩
  | isGlyph offset glyph =>
    let sensor : Sensor limits := .isGlyph offset glyph
    have passingTest : (sensorField sensor).observe board ∈ (glyphCases offset glyph).samples ↔
        sees board sensor = true := by
      rw [sees_eq_sensorPasses]
      simp [sensor, glyphCases, Field.observe, sensorField, sensorOffset, singletonSample,
        sensorPasses]
      constructor
      · intro present
        have samplesEqual := congrArg Subtype.val (List.mem_singleton.mp present)
        simpa using samplesEqual
      · intro sampled
        apply List.mem_singleton.mpr
        apply Subtype.ext
        simp [sampled]
    have response : State.take board stack
        (branchResponse (sensorField sensor) (glyphCases offset glyph) (fun _ => rest) board) =
        ⟨board, if sees board sensor then enter rest else .reply false, stack⟩ := by
      simp only [branchResponse]
      split
      · rename_i present
        simp only [passingTest.mp present, ite_true, take_enter]
      · rename_i missing
        have fails : ¬ sees board sensor = true := fun h => missing (passingTest.mpr h)
        simp only [fails]
        rfl
    change ∃ interval, UniqueRun memory
      ⟨board, .enter (.branch (sensorField sensor) (glyphCases offset glyph) (fun _ => rest)), stack⟩ [interval]
      ⟨board, if sees board sensor then enter rest else .reply false, stack⟩ ∧
      interval.physicalCharges = sourceCharges stack.length (Ink.probe sensor)
    rw [← response]
    refine ⟨_, .step (.branch board stack _ _ _) ?_ (.refl _), rfl⟩
    intro _ _ next
    cases next
    exact ⟨rfl, rfl⟩

private theorem sweepRun (board : Board limits) (stack : List (Frame limits))
    (sensor : Sensor limits) (sourceBody : Code limits) (body rest : Term limits) :
    ∃ interval, UniqueRun memory ⟨board, enter (.sweep sensor body rest), stack⟩ [interval]
      (if sees board sensor then ⟨board, enter body, .sweep sensor body rest :: stack⟩
       else ⟨board, enter rest, stack⟩) ∧
      interval.physicalCharges = sourceCharges stack.length (Ink.test sensor sourceBody) := by
  have response : State.take board stack (sweepResponse sensor body rest board) =
      (if sees board sensor then ⟨board, enter body, .sweep sensor body rest :: stack⟩
       else ⟨board, enter rest, stack⟩) := by
    rw [sees_eq_sensorPasses]
    simp only [sweepResponse, sweepCase]
    split
    · rfl
    · exact take_enter board stack rest
  rw [← response]
  refine ⟨_, .step (.sweep board stack sensor body rest) ?_ (.refl _), rfl⟩
  intro _ _ next
  change Step memory ⟨board, .enter (.sweep sensor body rest), stack⟩ _ _ at next
  cases next
  exact ⟨rfl, rfl⟩

private theorem resumeSweepRun (board : Board limits) (stack : List (Frame limits))
    (sensor : Sensor limits) (body rest : Term limits) (accepted : Bool) :
    UniqueRun memory ⟨board, .reply accepted, .sweep sensor body rest :: stack⟩
      [physical (.sweep sensor body rest :: stack) 1 0 0]
      ⟨board, if accepted then .enter (.sweep sensor body rest) else .reply false, stack⟩ := by
  refine .step (.resumeSweep board stack sensor body rest accepted) ?_ (.refl _)
  intro _ _ next
  cases next
  exact ⟨rfl, rfl⟩

/-- A completed source evaluation determines a paid execution for any learned memory and caller stack.
Its physical charges agree interval by interval, with recognition recorded by the controller. -/
theorem ofCode_execution {fuel : Nat} {code : Code limits} {input output : Board limits}
    {accepted : Bool} {oldTrace : SkillModel.Trace (Code limits)}
    (ran : Ink.eval fuel code input = some ((output, accepted), oldTrace))
    (memory : Memory limits) (stack : List (Frame limits)) :
    ∃ trace, UniqueRun memory ⟨input, enter (Term.ofCode code), stack⟩ trace
      ⟨output, .reply accepted, stack⟩ ∧
      trace.map Interval.physicalCharges = oldTrace.map (sourceCharges stack.length) := by
  induction fuel generalizing code input output accepted oldTrace stack with
  | zero => simp [Ink.eval] at ran
  | succ fuel ih =>
    cases code with
    | stop =>
      simp only [Ink.eval, Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
      exact ⟨[], .refl _, rfl⟩
    | move step rest =>
      let moved : Board limits := {input with pos := shift input.pos step.val}
      cases child : Ink.eval fuel rest moved with
      | none =>
        change (Ink.eval fuel rest moved >>= _) = _ at ran
        simp [child, bind, Option.bind] at ran
      | some result =>
        rcases result with ⟨⟨board, result⟩, moments⟩
        change (Ink.eval fuel rest moved >>= _) = _ at ran
        simp only [child, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
        obtain ⟨trace, tail, physicalTail⟩ := ih child stack
        refine ⟨_, (moveRun input stack step (Term.ofCode rest)).append tail, ?_⟩
        simp [physicalTail, Interval.physicalCharges, physical, Ink.walk, sourceCharges]
    | inferAt recollection rest =>
      cases filled : fill recollection input with
      | none => simp [Ink.eval, filled, bind, Option.bind] at ran
      | some updated =>
        cases child : Ink.eval fuel rest updated with
        | none => simp [Ink.eval, filled, child, bind, Option.bind] at ran
        | some result =>
          rcases result with ⟨⟨board, result⟩, moments⟩
          simp only [Ink.eval, filled, child, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at ran
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
          obtain ⟨interval, head, physicalHead⟩ := inferRun (memory := memory) input updated stack recollection (Term.ofCode rest) filled
          obtain ⟨trace, tail, physicalTail⟩ := ih child stack
          exact ⟨_, head.append tail, by simp [physicalHead, physicalTail]⟩
    | require sensor rest =>
      obtain ⟨interval, head, physicalHead⟩ := requireRun (memory := memory) input stack sensor (Term.ofCode rest)
      cases passes : sees input sensor with
      | false =>
        simp only [Ink.eval, passes, Bool.false_eq_true, ite_false, pure, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
        refine ⟨[interval], ?_, by simp [physicalHead]⟩
        simpa only [passes, Bool.false_eq_true, ite_false, Term.ofCode, Term.splice] using head
      | true =>
        cases child : Ink.eval fuel rest input with
        | none => simp [Ink.eval, passes, child, bind, Option.bind] at ran
        | some result =>
          rcases result with ⟨⟨board, result⟩, moments⟩
          simp only [Ink.eval, passes, ite_true, child, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at ran
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
          obtain ⟨trace, tail, physicalTail⟩ := ih child stack
          have tested := head
          simp only [passes, ite_true] at tested
          exact ⟨_, tested.append tail, by simp [physicalHead, physicalTail]⟩
    | sweep sensor body rest =>
      obtain ⟨interval, head, physicalHead⟩ := sweepRun (memory := memory) input stack sensor body (Term.ofCode body) (Term.ofCode rest)
      cases passes : sees input sensor with
      | false =>
        cases child : Ink.eval fuel rest input with
        | none => simp [Ink.eval, passes, child, bind, Option.bind] at ran
        | some result =>
          rcases result with ⟨⟨board, result⟩, moments⟩
          simp only [Ink.eval, passes, Bool.false_eq_true, ite_false, child, bind, Option.bind, pure,
            Option.some.injEq, Prod.mk.injEq] at ran
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
          obtain ⟨trace, tail, physicalTail⟩ := ih child stack
          simp only [passes, Bool.false_eq_true, ite_false] at head
          exact ⟨_, head.append tail, by simp [physicalHead, physicalTail]⟩
      | true =>
        cases child : Ink.eval fuel body input with
        | none => simp [Ink.eval, passes, child, bind, Option.bind] at ran
        | some result =>
          rcases result with ⟨⟨board, bodyAccepted⟩, bodyTrace⟩
          obtain ⟨bodyTracePaid, bodyPath, physicalBody⟩ :=
            ih child (.sweep sensor (Term.ofCode body) (Term.ofCode rest) :: stack)
          have resumed := resumeSweepRun (memory := memory) board stack sensor
            (Term.ofCode body) (Term.ofCode rest) bodyAccepted
          simp only [passes, ite_true] at head
          cases bodyAccepted with
          | false =>
            simp only [Ink.eval, passes, ite_true, child, bind, Option.bind, pure, Bool.false_eq_true, ite_false,
              Option.some.injEq, Prod.mk.injEq] at ran
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
            refine ⟨_, head.append (bodyPath.append resumed), ?_⟩
            simp only [List.singleton_append, List.map_cons, List.map_append,
              physicalHead, physicalBody, sourceCharges_inside] <;> rfl
          | true =>
            cases again : Ink.eval fuel (.sweep sensor body rest) board with
            | none => simp [Ink.eval, passes, child, again, bind, Option.bind] at ran
            | some result =>
              rcases result with ⟨⟨finalBoard, result⟩, moments⟩
              simp only [Ink.eval, passes, ite_true, child, again, bind, Option.bind, pure,
                Option.some.injEq, Prod.mk.injEq] at ran
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
              obtain ⟨trace, tail, physicalTail⟩ := ih again stack
              refine ⟨_, head.append (bodyPath.append (resumed.append tail)), ?_⟩
              simp only [List.singleton_append, List.map_cons, List.map_append, physicalHead,
                physicalBody, physicalTail, sourceCharges_inside] <;> rfl

/-- If the standing entry is the evaluated original program, every execution has its board and charge. -/
theorem ofCode_guarantees {fuel : Nat} {code : Code limits} {input output : Board limits}
    {oldTrace : SkillModel.Trace (Code limits)} {prices : SkillModel.Weights} {law : Overlap.Law}
    (ran : Ink.eval fuel code input = some ((output, true), oldTrace))
    (learned : Term.ofCode code ∈ memory.procedures) (entry : memory.entry = some (Term.ofCode code)) :
    ∃ trace, Submitted memory input trace output ∧
      Guarantees prices law memory input (fun board cost => board = output ∧ cost = charge prices law trace) := by
  obtain ⟨trace, path, _⟩ := ofCode_execution ran memory []
  refine ⟨trace, ⟨_, learned, entry, path.run⟩,
    ⟨_, learned, entry, path.finishes (.submit output)⟩, ?_⟩
  intro other board submitted
  obtain ⟨term, _, standing, otherPath⟩ := submitted
  rw [entry] at standing
  cases Option.some.inj standing
  obtain ⟨rfl, rfl⟩ := path.only_return rfl otherPath
  exact ⟨rfl, rfl⟩

end Ink.Control
