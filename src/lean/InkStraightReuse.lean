import InkSequence

set_option autoImplicit false

namespace Ink.Preparation
open Ink.Procedure SkillModel

variable {limits : Limits}

/-- A committing straight-line run whose entry, intermediate, and final boards admit no mastered run. -/
inductive ColdRun (mastered : Code limits → Prop) : Code limits → Board limits → Prop where
  | stop {board : Board limits} (cold : ∀ source, mastered source → ¬ Completed source board) :
      ColdRun mastered .stop board
  | move {step : UnitStep} {rest : Code limits} {input : Board limits}
      (cold : ∀ source, mastered source → ¬ Completed source input)
      (next : ColdRun mastered rest {input with pos := shift input.pos step.val}) :
      ColdRun mastered (.move step rest) input
  | require {sensor : Sensor limits} {rest : Code limits} {input : Board limits}
      (cold : ∀ source, mastered source → ¬ Completed source input)
      (passed : sees input sensor = true) (next : ColdRun mastered rest input) :
      ColdRun mastered (.require sensor rest) input
  | lookup {recollection : Recollection limits} {rest : Code limits} {input updated : Board limits}
      (cold : ∀ source, mastered source → ¬ Completed source input)
      (filled : fill recollection input = some updated) (next : ColdRun mastered rest updated) :
      ColdRun mastered (.inferAt recollection rest) input

theorem ColdRun.completed {mastered : Code limits → Prop} {code : Code limits} {board : Board limits}
    (witness : ColdRun mastered code board) : Completed code board := by
  induction witness with
  | stop _ => exact ⟨_, _, 1, [], rfl⟩
  | @move step rest input _ _ ih =>
    obtain ⟨output, actions, fuel, trace, ran⟩ := ih
    exact ⟨output, .move step :: actions, fuel+1, walk :: trace, by simp [evaluate, ran]⟩
  | @require sensor rest input _ passed _ ih =>
    obtain ⟨output, actions, fuel, trace, ran⟩ := ih
    exact ⟨output, .require sensor true :: actions, fuel+1, probe sensor :: trace,
      by simp [evaluate, passed, ran]⟩
  | @lookup recollection rest input updated _ filled _ ih =>
    obtain ⟨output, actions, fuel, trace, ran⟩ := ih
    exact ⟨output, .lookup recollection.target recollection.inputs (sample updated recollection.target) :: actions,
      fuel+1, Ink.lookup recollection :: trace, by simp [evaluate, filled, ran]⟩

theorem ColdRun.cold {mastered : Code limits → Prop} {code : Code limits} {board : Board limits}
    (witness : ColdRun mastered code board) : ∀ source, mastered source → ¬ Completed source board := by
  cases witness <;> assumption

theorem ColdRun.unprepared {prices : Weights} {mastered : Code limits → Prop}
    {scope : Board limits → Prop} {code : Code limits} {board : Board limits} {work peak : Nat}
    (witness : ColdRun mastered code board)
    (derived : Derives prices mastered scope code work peak) :
    Derives prices (fun _ => False) scope code work peak := by
  induction derived generalizing board with
  | stop => exact .stop
  | move _ ih =>
    cases witness with
    | move _ next => exact .move (ih next)
  | probe _ ih =>
    cases witness with
    | require _ _ next => exact .probe (ih next)
  | lookup _ ih =>
    cases witness with
    | lookup _ _ next => exact .lookup (ih next)
  | sweep _ _ _ _ => cases witness
  | reuse _ available _ _ =>
    obtain ⟨source, entry, output, actions, known, rfl, ran⟩ :=
      mastered_source_runs (scope := (· = board))
        (fun _ equal => equal.symm ▸ witness.completed) ⟨board, rfl⟩ available
    exact (witness.cold source known ⟨output, actions, ran⟩).elim

private theorem stop_of_empty_actions {code : Code limits} {board : Board limits}
    {output : Board limits × Bool} (ran : Runs code board output []) : code = .stop := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    cases code <;> simp only [evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_false, false_and] at ran
      | contradiction
    rfl

private theorem move_of_action {code : Code limits} {board : Board limits}
    {output : Board limits × Bool} {step : UnitStep} {actions : List (Action limits)}
    (ran : Runs code board output (.move step :: actions)) :
    ∃ rest, code = .move step rest ∧
      Runs rest {board with pos := shift board.pos step.val} output actions := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    cases code <;> simp only [evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
          Action.move.injEq, and_false, false_and] at ran
      | contradiction
    rename_i original rest _ _ result evaluated
    obtain ⟨resultBoard, resultActions, resultTrace⟩ := result
    obtain ⟨rfl, ⟨rfl, rfl⟩, _⟩ := ran
    exact ⟨rest, rfl, fuel, resultTrace, evaluated⟩

private theorem require_of_action {code : Code limits} {board : Board limits}
    {output : Board limits × Bool} {sensor : Sensor limits} {actions : List (Action limits)}
    (ran : Runs code board output (.require sensor true :: actions)) :
    ∃ rest, code = .require sensor rest ∧ Runs rest board output actions := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    cases code <;> simp only [evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
          Action.require.injEq, and_false, false_and] at ran
      | contradiction
    rename_i original rest _ _ _ result evaluated
    obtain ⟨resultBoard, resultActions, resultTrace⟩ := result
    obtain ⟨rfl, ⟨⟨rfl, _⟩, rfl⟩, _⟩ := ran
    exact ⟨rest, rfl, fuel, resultTrace, evaluated⟩

private theorem fill_writes_at {recollection : Recollection limits} {input updated : Board limits}
    (filled : fill recollection input = some updated) :
    ∃ glyph, sample updated recollection.target = some glyph ∧
      updated = {input with ink := fun site => if site = shift input.pos recollection.target.val then some glyph else input.ink site} := by
  simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at filled
  obtain ⟨_, _, samples, _, glyph, _, rfl⟩ := filled
  exact ⟨glyph, by simp [sample], rfl⟩

private theorem lookup_continues {recollection : Recollection limits} {rest : Code limits}
    {board updated : Board limits} {output : Board limits × Bool}
    {first : Action limits} {actions : List (Action limits)}
    (ran : Runs (.inferAt recollection rest) board output (first :: actions))
    (filled : fill recollection board = some updated) : Runs rest updated output actions := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    simp only [evaluate, filled, bind, Option.bind, pure] at ran
    split at ran
    · simp at ran
    rename_i result later
    obtain ⟨output', restActions, restTrace⟩ := result
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at ran
    obtain ⟨rfl, ⟨_, rfl⟩, _⟩ := ran
    exact ⟨fuel, restTrace, later⟩

private theorem ColdRun.identifying_run {mastered : Code limits → Prop}
    {code : Code limits} {board : Board limits} (witness : ColdRun mastered code board) :
    ∃ output actions, Runs code board output actions ∧
      ∀ alternative, Runs alternative board output actions → ColdRun mastered alternative board := by
  induction witness with
  | stop cold =>
    exact ⟨_, [], ⟨1, [], rfl⟩, fun alternative ran => (stop_of_empty_actions ran).symm ▸ .stop cold⟩
  | @move step rest input cold _ ih =>
    obtain ⟨output, actions, ⟨fuel, trace, ran⟩, characterizes⟩ := ih
    refine ⟨output, .move step :: actions, ⟨fuel+1, walk :: trace, by simp [evaluate, ran]⟩, ?_⟩
    intro alternative replay
    obtain ⟨rest, rfl, later⟩ := move_of_action replay
    exact .move cold (characterizes rest later)
  | @require sensor rest input cold passed _ ih =>
    obtain ⟨output, actions, ⟨fuel, trace, ran⟩, characterizes⟩ := ih
    refine ⟨output, .require sensor true :: actions,
      ⟨fuel+1, probe sensor :: trace, by simp [evaluate, passed, ran]⟩, ?_⟩
    intro alternative replay
    obtain ⟨rest, rfl, later⟩ := require_of_action replay
    exact .require cold passed (characterizes rest later)
  | @lookup recollection rest input updated cold filled _ ih =>
    obtain ⟨output, actions, ⟨fuel, trace, ran⟩, characterizes⟩ := ih
    obtain ⟨glyph, wrote, boardShape⟩ := fill_writes_at filled
    refine ⟨output, .lookup recollection.target recollection.inputs (some glyph) :: actions,
      ⟨fuel+1, Ink.lookup recollection :: trace, by simp [evaluate, filled, ran, wrote]⟩, ?_⟩
    intro alternative replay
    obtain ⟨otherTable, otherRest, otherUpdated, rfl, samePort, _, otherFill, otherWritten⟩ :=
      first_lookup replay
    obtain ⟨otherGlyph, otherWrote, otherShape⟩ := fill_writes_at otherFill
    have sameGlyph := Option.some.inj (otherWrote.symm.trans otherWritten)
    have sameBoard : otherUpdated = updated := by rw [otherShape, boardShape, samePort, sameGlyph]
    rw [sameBoard] at otherFill
    exact .lookup cold otherFill (characterizes otherRest (lookup_continues replay otherFill))

/-- The public actions identify the same sequence of boards in every equivalent realization. -/
theorem ColdRun.transport {mastered : Code limits → Prop} {code alternative : Code limits}
    {board : Board limits} (witness : ColdRun mastered code board) (same : Equivalent alternative code) :
    ColdRun mastered alternative board := by
  obtain ⟨output, actions, ran, characterizes⟩ := witness.identifying_run
  exact characterizes alternative ((same board output actions).mpr ran)

/-- A cold run on the target leaves exactly the same attainable preparation charges. -/
theorem unchanged_achievable_of_cold_run {prices : Weights} {mastered : Code limits → Prop}
    {target : Code limits} {board : Board limits} {work peak : Nat}
    (cold : ColdRun mastered target board) :
    Achievable prices mastered target work peak ↔ Achievable prices (fun _ => False) target work peak := by
  constructor
  · rintro ⟨realization, same, derived⟩
    exact ⟨realization, same, (cold.transport same).unprepared derived⟩
  · intro achievable
    exact achievable.monotone (fun _ impossible => impossible.elim)

end Ink.Preparation
