import InkPreparation

/-! A mastered occupancy check prepares a procedure that checks and then moves. -/

set_option autoImplicit false

namespace CompoundReuse

open Ink Ink.Preparation SkillModel

private def limits : Limits := ⟨2, 0, 1, 1⟩
private abbrev Program := Code limits
private def occupied : Sensor limits := .occupied ⟨(0, 0), by decide⟩
private def east : UnitStep := ⟨(1, 0), by decide⟩
private def prices : Weights := ⟨1, 1, 1, 1, 1, by decide⟩
private def check : Program := .require occupied .stop
private def checkAndMove : Program := .require occupied (.move east .stop)
private def filled : Board limits := ⟨fun _ => some ⟨0, by decide⟩, (0, 0)⟩
private def moved : Board limits := { filled with pos := shift filled.pos east.val }

private theorem filled_run :
    Procedure.Runs checkAndMove filled (moved, true) [.require occupied true, .move east] :=
  ⟨3, [probe occupied, walk], rfl⟩

/-- The check can be replayed as a whole while studying the larger procedure. -/
theorem prepared : Achievable prices (· = check) checkAndMove 3 1 := by
  refine ⟨checkAndMove, Procedure.Equivalent.refl _, ?_⟩
  have derives := Derives.reuse (prices := prices) (mastered := (· = check))
    (scope := Completed checkAndMove) (segment := check) (rest := .move east .stop)
    ⟨filled, _, _, filled_run⟩ ⟨check, rfl, Procedure.Equivalent.refl check⟩
    (.move .stop)
  exact derives

private theorem first_move {program : Program} {output : Board limits × Bool}
    (ran : Procedure.Runs program filled output [.move east]) :
    ∃ step rest, program = .move step rest := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [Procedure.evaluate] at ran
  | succ fuel =>
    cases program <;> simp only [Procedure.evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at ran
      | contradiction
    all_goals grind

private theorem required_move {program : Program}
    (ran : Procedure.Runs program filled (moved, true) [.require occupied true, .move east]) :
    ∃ sensor step rest, program = .require sensor (.move step rest) := by
  obtain ⟨fuel, trace, ran⟩ := ran
  cases fuel with
  | zero => simp [Procedure.evaluate] at ran
  | succ fuel =>
    cases program <;> simp only [Procedure.evaluate, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at ran
      | contradiction
    all_goals try solve | grind
    rename_i sensor rest passed opt cont result equation
    have tail : Procedure.Runs rest filled (moved, true) [.move east] := by
      refine ⟨fuel, result.2.2, ?_⟩
      simpa only [← ran.1, ← ran.2.1.2] using equation
    obtain ⟨step, next, same⟩ := first_move tail
    exact ⟨sensor, step, next, congrArg (Code.require sensor) same⟩

private theorem cold_required_move {scope : Board limits → Prop} {program : Program}
    {work peak : Nat} (studied : Derives prices (fun _ => False) scope program work peak)
    (shape : ∃ sensor step rest, program = .require sensor (.move step rest)) : 4 ≤ work := by
  cases studied with
  | stop | move | lookup | sweep => obtain ⟨_, _, _, impossible⟩ := shape; cases impossible
  | reuse _ known _ => obtain ⟨_, impossible, _⟩ := known; exact impossible.elim
  | probe tail =>
    obtain ⟨_, _, _, same⟩ := shape
    cases same
    have bound := tail.physicalWork_le
    simp [physicalWork, outline, prices, walk, Ink.probe] at bound ⊢
    omega

/-- The cold lower bound holds over all equivalent written realizations. -/
theorem cold {work peak : Nat}
    (possible : Achievable prices (fun _ => False) checkAndMove work peak) : 4 ≤ work := by
  obtain ⟨_, same, studied⟩ := possible
  exact cold_required_move studied (required_move ((same _ _ _).mpr filled_run))

private def glyphTest (glyph : Glyph limits) : Sensor limits :=
  .isGlyph ⟨(0, 0), by decide⟩ glyph

private def blocked (suffix : Program) : Program :=
  .require (glyphTest ⟨0, by decide⟩) (.require (glyphTest ⟨1, by decide⟩) suffix)

private theorem blocked_equivalent (left right : Program) :
    Procedure.Equivalent (blocked left) (blocked right) := by
  apply Procedure.incompatible_requirements
  intro board passes
  simp only [glyphTest, sees, beq_iff_eq] at passes
  simp [glyphTest, sees, passes]

/-- Changing unreachable code in a donor and target preserves achievable charges. -/
theorem unreachable_suffix {work peak : Nat} :
    Achievable prices (· = blocked .stop) (blocked check) work peak ↔
      Achievable prices (· = blocked check) (blocked checkAndMove) work peak := by
  apply Achievable.congr (blocked_equivalent _ _)
  intro segment
  constructor
  · rintro ⟨_, rfl, same⟩
    exact ⟨_, rfl, (blocked_equivalent check .stop).trans same⟩
  · rintro ⟨_, rfl, same⟩
    exact ⟨_, rfl, (blocked_equivalent .stop check).trans same⟩

end CompoundReuse
