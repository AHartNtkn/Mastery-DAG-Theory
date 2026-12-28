import InkMachine

/-! Public action graphs of intact Ink computations. -/

set_option autoImplicit false

namespace Ink.Procedure

open SkillModel

variable {limits : Limits}

/-- A public interval of an Ink execution, with ports relative to the cursor. -/
inductive Action (limits : Limits) where
  | move (step : UnitStep)
  | lookup (target : Offset limits) (inputs : List (Offset limits)) (written : Option (Glyph limits))
  | require (sensor : Sensor limits) (passed : Bool)
  | sweepTest (sensor : Sensor limits) (entered : Bool)
  | sweepReturn (committed : Bool)

/-- Ink evaluation with public actions recorded alongside the original accounting. -/
def evaluate : Nat → Code limits → Board limits →
    Option ((Board limits × Bool) × List (Action limits) × Trace (Code limits))
  | 0, _, _ => none
  | _ + 1, .stop, board => some ((board, true), [], [])
  | fuel + 1, .move step rest, board => do
    let (output, actions, trace) ← evaluate fuel rest { board with pos := shift board.pos step.val }
    return (output, .move step :: actions, walk :: trace)
  | fuel + 1, .inferAt recollection rest, board => do
    let updated ← fill recollection board
    let (output, actions, trace) ← evaluate fuel rest updated
    return (output, .lookup recollection.target recollection.inputs (sample updated recollection.target) :: actions,
      lookup recollection :: trace)
  | fuel + 1, .require sensor rest, board => do
    if sees board sensor then
      let (output, actions, trace) ← evaluate fuel rest board
      return (output, .require sensor true :: actions, probe sensor :: trace)
    else
      return ((board, false), [.require sensor false], [probe sensor])
  | fuel + 1, .sweep sensor body rest, board => do
    if sees board sensor then
      let (returned, bodyActions, bodyTrace) ← evaluate fuel body board
      let (output, actions, trace) ←
        if returned.2 then evaluate fuel (.sweep sensor body rest) returned.1
        else some (returned, [], [])
      return (output, .sweepTest sensor true :: (bodyActions ++ .sweepReturn returned.2 :: actions),
        test sensor body :: (inside sensor body bodyTrace ++ resumeAt sensor body :: trace))
    else
      let (output, actions, trace) ← evaluate fuel rest board
      return (output, .sweepTest sensor false :: actions, test sensor body :: trace)

/-- The labelled graph contains each finite commit or decline on every entry board.
An undefined execution contributes no edge. -/
def Runs (code : Code limits) (input : Board limits) (output : Board limits × Bool)
    (actions : List (Action limits)) : Prop :=
  ∃ fuel trace, evaluate fuel code input = some (output, actions, trace)

/-- Equivalence is equality of the labelled execution graphs. -/
def Equivalent (left right : Code limits) : Prop :=
  ∀ input output actions, Runs left input output actions ↔ Runs right input output actions

theorem Equivalent.refl (code : Code limits) : Equivalent code code :=
  fun _ _ _ => Iff.rfl

theorem Equivalent.symm {left right : Code limits} (same : Equivalent left right) :
    Equivalent right left :=
  fun input output actions => (same input output actions).symm

theorem Equivalent.trans {left middle right : Code limits}
    (first : Equivalent left middle) (second : Equivalent middle right) : Equivalent left right :=
  fun input output actions => (first input output actions).trans (second input output actions)

/-- A successful standalone lookup records its actual ports and written value. -/
theorem standalone_lookup_runs {recollection : Recollection limits} {input updated : Board limits}
    (written : fill recollection input = some updated) :
    Runs (.inferAt recollection .stop) input (updated, true)
      [.lookup recollection.target recollection.inputs (sample updated recollection.target)] := by
  exact ⟨2, [lookup recollection], by simp [evaluate, written]⟩

/-- An initial lookup action came from an initial inference at its recorded ports. -/
theorem first_lookup {code : Code limits} {input : Board limits} {output : Board limits × Bool}
    {target : Offset limits} {inputs : List (Offset limits)} {glyph : Option (Glyph limits)}
    {actions : List (Action limits)}
    (ran : Runs code input output (.lookup target inputs glyph :: actions)) :
    ∃ recollection rest updated, code = .inferAt recollection rest ∧ recollection.target = target ∧ recollection.inputs = inputs ∧
      fill recollection input = some updated ∧ sample updated recollection.target = glyph := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    cases code <;> simp only [evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
          Action.lookup.injEq] at ran
      | contradiction
    all_goals grind

/-- Two incompatible requirements prevent every entry board from reaching either suffix. -/
theorem incompatible_requirements (first second : Sensor limits)
    (incompatible : ∀ board : Board limits, sees board first = true → sees board second = false)
    (left right : Code limits) :
    Equivalent (.require first (.require second left)) (.require first (.require second right)) := by
  intro input output actions
  have independent (suffix alternative : Code limits) (fuel : Nat) :
      evaluate fuel (.require first (.require second suffix)) input =
      evaluate fuel (.require first (.require second alternative)) input := by
    cases fuel with
    | zero => rfl
    | succ remaining =>
      cases firstResult : sees input first with
      | false => simp [evaluate, firstResult]
      | true =>
        cases remaining with
        | zero => simp [evaluate, firstResult]
        | succ remaining => simp [evaluate, firstResult, incompatible input firstResult]
  exact ⟨fun ⟨fuel, trace, ran⟩ => ⟨fuel, trace, (independent left right fuel).symm.trans ran⟩,
    fun ⟨fuel, trace, ran⟩ => ⟨fuel, trace, (independent left right fuel).trans ran⟩⟩

/-- Forgetting the public actions recovers the original evaluation at each budget. -/
theorem evaluate_forget (fuel : Nat) (code : Code limits) (input : Board limits) :
    (evaluate fuel code input).map (fun (output, _, trace) => (output, trace)) =
      eval fuel code input := by
  induction fuel generalizing code input with
  | zero => rfl
  | succ fuel ih =>
    cases code <;> simp only [evaluate, eval, bind, Option.bind, pure]
    all_goals repeat' first | split | simp only [Option.map_some, Option.map_none]
    all_goals grind

/-- Every old completed evaluation has an action record with its exact original accounting. -/
theorem eval_iff_exists_actions {fuel : Nat} {code : Code limits} {input : Board limits}
    {output : Board limits × Bool} {trace : Trace (Code limits)} :
    eval fuel code input = some (output, trace) ↔
      ∃ actions, evaluate fuel code input = some (output, actions, trace) := by
  rw [← evaluate_forget]
  cases h : evaluate fuel code input with
  | none => simp
  | some result =>
    obtain ⟨resultOutput, actions, resultTrace⟩ := result
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨hout, htrace⟩ => ⟨actions, hout, rfl, htrace⟩,
      fun ⟨_, hout, _, htrace⟩ => ⟨hout, htrace⟩⟩

/-- The physical interval consists of ticks, held slots and fresh marks. -/
def physical (moment : Event limits) : Nat × Nat × Nat :=
  (moment.ticks, moment.shared, moment.marks)

private def physicalWith (held : Nat) (moment : Event limits) : Nat × Nat × Nat :=
  (moment.ticks, held + moment.shared, moment.marks)

private def intervals : Nat → List (Action limits) → List (Nat × Nat × Nat)
  | _, [] => []
  | held, .move _ :: rest => (1, held, 0) :: intervals held rest
  | held, .lookup _ inputs _ :: rest =>
    (inputs.length + 1 + 1, held + (inputs.length + 1), 1) :: intervals held rest
  | held, .require _ _ :: rest => (2, held + 1, 0) :: intervals held rest
  | held, .sweepTest _ entered :: rest =>
    (2, held + 1, 0) :: intervals (if entered then held + 1 else held) rest
  | held, .sweepReturn _ :: rest => (1, held, 0) :: intervals (held - 1) rest

private theorem physical_inside (held : Nat) (sensor : Sensor limits) (body : Code limits)
    (trace : Trace (Code limits)) :
    (inside sensor body trace).map (physicalWith held) = trace.map (physicalWith (held + 1)) := by
  simp [inside, suspend, List.map_map, Function.comp_def, physicalWith, Nat.add_assoc]

private theorem evaluate_intervals {fuel : Nat} {code : Code limits} {input : Board limits}
    {output : Board limits × Bool} {actions : List (Action limits)} {trace : Trace (Code limits)}
    (ran : evaluate fuel code input = some (output, actions, trace))
    (held : Nat) (following : List (Action limits)) :
    intervals held (actions ++ following) =
      trace.map (physicalWith held) ++ intervals held following := by
  induction fuel generalizing code input output actions trace held following with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases code <;> simp only [evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
      | contradiction
    all_goals obtain ⟨rfl, rfl, rfl⟩ := ran
    all_goals
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, intervals,
        physicalWith, walk, lookup, probe, test, resumeAt, physical_inside, List.map_append,
        Nat.add_zero, List.append_assoc, Bool.false_eq_true, ↓reduceIte]
    all_goals try rfl
    all_goals try rw [ih (by assumption)]
    all_goals try rfl
    all_goals grind [intervals, physicalWith, resumeAt]

/-- Equivalent procedures give the same output and physical intervals on a completed visit. -/
theorem Equivalent.eval_physical {left right : Code limits} {input : Board limits}
    {output : Board limits × Bool} {trace : Trace (Code limits)}
    (same : Equivalent left right) (ran : ∃ fuel, eval fuel left input = some (output, trace)) :
    ∃ otherTrace, (∃ fuel, eval fuel right input = some (output, otherTrace)) ∧
      otherTrace.map physical = trace.map physical := by
  obtain ⟨fuel, ran⟩ := ran
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  obtain ⟨otherFuel, otherTrace, otherLabelled⟩ :=
    (same input output actions).mp ⟨fuel, trace, labelled⟩
  refine ⟨otherTrace, ⟨otherFuel, eval_iff_exists_actions.mpr ⟨actions, otherLabelled⟩⟩, ?_⟩
  have original := evaluate_intervals labelled 0 []
  have replacement := evaluate_intervals otherLabelled 0 []
  have zeroHeld : physicalWith (limits := limits) 0 = physical := by
    funext moment
    simp [physicalWith, physical]
  simpa [intervals, zeroHeld] using replacement.symm.trans original

/-- A common movement prefix preserves graph equivalence. -/
theorem Equivalent.move {left right : Code limits} (same : Equivalent left right) (step : UnitStep) :
    Equivalent (.move step left) (.move step right) := by
  intro input output actions
  have lift {source destination : Code limits} (rel : Equivalent source destination)
      (ran : Runs (.move step source) input output actions) :
      Runs (.move step destination) input output actions := by
    obtain ⟨fuel, trace, ran⟩ := ran
    cases fuel with
    | zero => simp [evaluate] at ran
    | succ fuel =>
      let moved := { input with pos := shift input.pos step.val }
      cases before : evaluate fuel source moved with
      | none => simp [moved, evaluate, before] at ran
      | some result =>
        obtain ⟨childOutput, childActions, childTrace⟩ := result
        change evaluate fuel source { input with pos := shift input.pos step.val } =
          some (childOutput, childActions, childTrace) at before
        simp [evaluate, before] at ran
        obtain ⟨rfl, rfl, rfl⟩ := ran
        obtain ⟨otherFuel, otherTrace, after⟩ := (rel moved childOutput childActions).mp
          ⟨fuel, childTrace, before⟩
        refine ⟨otherFuel + 1, walk :: otherTrace, ?_⟩
        change evaluate otherFuel destination { input with pos := shift input.pos step.val } =
          some (childOutput, childActions, otherTrace) at after
        simp [evaluate, after]
  exact ⟨lift same, lift same.symm⟩

end Ink.Procedure
