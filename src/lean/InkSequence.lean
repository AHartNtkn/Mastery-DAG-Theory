import InkPreparation

/-! Composition of public Ink action graphs. -/

set_option autoImplicit false

namespace Ink.Procedure

open Ink.Preparation SkillModel

variable {limits : Limits}

private theorem evaluate_stable {fuel extra : Nat} (enough : fuel ≤ extra)
    {code : Code limits} {input : Board limits} {output : Board limits × Bool}
    {actions : List (Action limits)} {trace : Trace (Code limits)}
    (ran : evaluate fuel code input = some (output, actions, trace)) :
    evaluate extra code input = some (output, actions, trace) := by
  induction fuel generalizing extra code input output actions trace with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases extra with
    | zero => omega
    | succ extra =>
      have stableChild := @ih extra (by omega)
      cases code <;> simp only [evaluate, bind, Option.bind, pure] at ran ⊢
      all_goals repeat' first
        | split at ran
        | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
        | contradiction
      all_goals grind

private theorem split_prepend {first suffix lifted : Code limits}
    {input original : Board limits} {output : Board limits × Bool}
    {actions leading : List (Action limits)}
    (split : (output.2 = false ∧ Runs first input output actions) ∨
      ∃ middle front tail, Runs first input (middle, true) front ∧
        Runs suffix middle output tail ∧ actions = front ++ tail)
    (lift : ∀ result trail, Runs first input result trail →
      Runs lifted original result (leading ++ trail)) :
    (output.2 = false ∧ Runs lifted original output (leading ++ actions)) ∨
      ∃ middle front tail, Runs lifted original (middle, true) front ∧
        Runs suffix middle output tail ∧ leading ++ actions = front ++ tail := by
  rcases split with ⟨decline, ran⟩ | ⟨middle, front, tail, ran, later, rfl⟩
  · exact .inl ⟨decline, lift _ _ ran⟩
  · exact .inr ⟨middle, leading ++ front, tail, lift _ _ ran, later,
      (List.append_assoc _ _ _).symm⟩

private theorem append_split {fuel : Nat} {first suffix : Code limits} {input : Board limits}
    {output : Board limits × Bool} {actions : List (Action limits)} {trace : Trace (Code limits)}
    (ran : evaluate fuel (append first suffix) input = some (output, actions, trace)) :
    (output.2 = false ∧ Runs first input output actions) ∨
      ∃ middle front tail, Runs first input (middle, true) front ∧
        Runs suffix middle output tail ∧ actions = front ++ tail := by
  induction fuel generalizing first input output actions trace with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases first <;> simp only [append, evaluate, bind, Option.bind, pure] at ran
    next =>
      exact .inr ⟨input, [], actions, ⟨1, [], rfl⟩, ⟨fuel + 1, trace, ran⟩, rfl⟩
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
      | contradiction
    all_goals obtain ⟨rfl, rfl, rfl⟩ := ran
    · rename_i step rest _ _ result child
      exact split_prepend (leading := [.move step]) (ih (show _ = some (_, _, _) from child))
        (fun _ _ ⟨budget, _, ran⟩ => ⟨budget + 1, _, by simp [evaluate, ran] <;> rfl⟩)
    · rename_i table rest _ _ updated written _ _ result child
      exact split_prepend (leading := [.lookup table.target table.inputs (sample updated table.target)])
        (ih (show _ = some (_, _, _) from child))
        (fun _ _ ⟨budget, _, ran⟩ => ⟨budget + 1, _, by simp [evaluate, written, ran] <;> rfl⟩)
    · rename_i sensor rest visible _ _ result child
      exact split_prepend (leading := [.require sensor true])
        (ih (show _ = some (_, _, _) from child))
        (fun _ _ ⟨budget, _, ran⟩ => ⟨budget + 1, _, by simp [evaluate, visible, ran] <;> rfl⟩)
    · exact .inl ⟨rfl, 1, _, by simp [evaluate, *] <;> rfl⟩
    · rename_i sensor body rest visible _ _ bodyResult bodyRan returned _ _ result child
      rw [← List.singleton_append (x := Action.sweepReturn bodyResult.1.2),
        ← List.append_assoc, ← List.cons_append]
      refine split_prepend (lifted := .sweep sensor body rest) (original := input)
        (leading := .sweepTest sensor true :: (bodyResult.2.1 ++ [.sweepReturn bodyResult.1.2]))
        (ih (first := .sweep sensor body rest) (show _ = some (_, _, _) from child)) ?_
      rintro result trail ⟨budget, account, ran⟩
      have lifted := evaluate_stable (extra := max fuel budget) (Nat.le_max_left ..)
        (show _ = some (_, _, _) from bodyRan)
      have later := evaluate_stable (extra := max fuel budget) (Nat.le_max_right ..) ran
      exact ⟨max fuel budget + 1, _, by simp [evaluate, visible, lifted, returned, later] <;> rfl⟩
    · rename_i sensor body rest visible _ _ result bodyRan declined
      have decline : result.1.2 = false := by simpa using declined
      exact .inl ⟨decline, fuel + 1, _, by simp [evaluate, visible, bodyRan, decline] <;> rfl⟩
    · rename_i sensor body rest visible _ _ result child
      exact split_prepend (leading := [.sweepTest sensor false])
        (ih (show _ = some (_, _, _) from child))
        (fun _ _ ⟨budget, _, ran⟩ => ⟨budget + 1, _, by simp [evaluate, visible, ran] <;> rfl⟩)

private theorem append_evaluate {fuel extra : Nat} {first suffix : Code limits} {input : Board limits}
    {output later : Board limits × Bool} {actions tail : List (Action limits)}
    {trace account : Trace (Code limits)}
    (ran : evaluate fuel first input = some (output, actions, trace))
    (following : output.2 = true → evaluate extra suffix output.1 = some (later, tail, account)) :
    evaluate (extra + fuel) (append first suffix) input =
      if output.2 then some (later, actions ++ tail, trace ++ account)
      else some (output, actions, trace) := by
  induction fuel generalizing first input output actions trace with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases first <;> simp only [append, evaluate, bind, Option.bind, pure, Nat.add_succ] at ran ⊢
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
      | contradiction
    all_goals obtain ⟨rfl, rfl, rfl⟩ := ran
    · simpa using evaluate_stable (extra := extra + fuel + 1) (by omega) (following rfl)
    · rename_i step rest _ _ result child
      rw [ih (show _ = some (_, _, _) from child) following]
      by_cases committed : result.1.2 = true <;> simp [committed]
    · rename_i table rest _ _ updated written _ _ result child
      simp only [written]
      rw [ih (show _ = some (_, _, _) from child) following]
      by_cases committed : result.1.2 = true <;> simp [committed]
    · rename_i sensor rest visible _ _ result child
      simp only [visible, ↓reduceIte]
      rw [ih (show _ = some (_, _, _) from child) following]
      by_cases committed : result.1.2 = true <;> simp [committed]
    · simp [*]
    · rename_i sensor body rest visible _ _ bodyResult bodyRan returned _ _ result child
      have bodyStable := evaluate_stable (extra := extra + fuel) (by omega)
        (show _ = some (_, _, _) from bodyRan)
      simp only [visible, ↓reduceIte, bodyStable, returned]
      have composed := ih (first := .sweep sensor body rest) (show _ = some (_, _, _) from child) following
      simp only [append] at composed
      rw [composed]
      by_cases committed : result.1.2 = true <;> simp [committed, List.append_assoc]
    · rename_i sensor body rest visible _ _ result bodyRan declined
      have bodyStable := evaluate_stable (extra := extra + fuel) (by omega)
        (show _ = some (_, _, _) from bodyRan)
      simp [visible, bodyStable, declined]
    · rename_i sensor body rest visible _ _ result child
      simp only [visible]
      rw [ih (show _ = some (_, _, _) from child) following]
      by_cases committed : result.1.2 = true <;> simp [committed]

/-- A sequential run either declines in the first segment or commits there and runs its suffix. -/
theorem runs_append {first suffix : Code limits} {input : Board limits}
    {output : Board limits × Bool} {actions : List (Action limits)} :
    Runs (append first suffix) input output actions ↔
      (output.2 = false ∧ Runs first input output actions) ∨
        ∃ middle front tail, Runs first input (middle, true) front ∧
          Runs suffix middle output tail ∧ actions = front ++ tail := by
  constructor
  · rintro ⟨fuel, trace, ran⟩
    exact append_split ran
  · rintro (⟨decline, fuel, trace, ran⟩ | ⟨middle, front, tail, ⟨fuel, trace, ran⟩,
      ⟨extra, account, following⟩, rfl⟩)
    · refine ⟨fuel, trace, ?_⟩
      have composed := append_evaluate (suffix := suffix) (extra := 0) (later := output)
        (tail := []) (account := []) ran (by simp [decline])
      simpa [decline] using composed
    · exact ⟨extra + fuel, trace ++ account,
        by simpa using append_evaluate ran (fun _ => following)⟩

/-- Equivalent segments can be substituted in either side of sequential composition. -/
theorem Equivalent.append {first first' suffix suffix' : Code limits}
    (sameFirst : Equivalent first first') (sameSuffix : Equivalent suffix suffix') :
    Equivalent (append first suffix) (append first' suffix') := by
  intro input output actions
  simp only [runs_append, sameFirst _ _ _, sameSuffix _ _ _]

private theorem runs_output_unique {code : Code limits} {input : Board limits}
    {left right : Board limits × Bool} {leftActions rightActions : List (Action limits)}
    (first : Runs code input left leftActions) (second : Runs code input right rightActions) :
    left = right := by
  obtain ⟨firstFuel, _, first⟩ := first
  obtain ⟨secondFuel, _, second⟩ := second
  have first' := evaluate_stable (Nat.le_max_left firstFuel secondFuel) first
  have second' := evaluate_stable (Nat.le_max_right firstFuel secondFuel) second
  exact congrArg Prod.fst (Option.some.inj (first'.symm.trans second'))

/-- A complete sequential run on an entry exercises any mastered realization of its first segment. -/
theorem mastered_source_runs {scope : Board limits → Prop} {mastered : Code limits → Prop}
    {segment rest : Code limits}
    (complete : ∀ board, scope board → Completed (append segment rest) board)
    (nonempty : ∃ board, scope board) (available : Available mastered segment) :
    ∃ source board output actions, mastered source ∧ scope board ∧ Runs source board output actions := by
  obtain ⟨source, known, same⟩ := available
  obtain ⟨board, inScope⟩ := nonempty
  obtain ⟨output, actions, finished⟩ := complete board inScope
  rcases runs_append.mp finished with ⟨_, ran⟩ | ⟨middle, front, _, ran, _, _⟩
  · exact ⟨source, board, output, actions, known, inScope, (same _ _ _).mpr ran⟩
  · exact ⟨source, board, (middle, true), front, known, inScope, (same _ _ _).mpr ran⟩

/-- Every board reached by a committed segment admits a complete suffix run. -/
theorem completed_after {scope : Board limits → Prop} {segment rest : Code limits}
    (complete : ∀ board, scope board → Completed (append segment rest) board)
    {board : Board limits} (reached : After scope segment board) : Completed rest board := by
  obtain ⟨input, actions, inScope, committed⟩ := reached
  obtain ⟨output, combined, finished⟩ := complete input inScope
  rcases runs_append.mp finished with ⟨declined, ran⟩ | ⟨middle, _, _, ran, later, _⟩
  · have equal := congrArg Prod.snd (runs_output_unique committed ran)
    simp [declined] at equal
  · have equal := congrArg Prod.fst (runs_output_unique committed ran)
    change board = middle at equal
    subst middle
    exact ⟨_, _, later⟩

private theorem completed_move {step : UnitStep} {rest : Code limits} {input : Board limits}
    (done : Completed (.move step rest) input) :
    Completed rest { input with pos := shift input.pos step.val } := by
  obtain ⟨output, actions, fuel, trace, ran⟩ := done
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    simp only [evaluate, bind, Option.bind, pure] at ran
    split at ran
    · contradiction
    · rename_i child childRan
      exact ⟨child.1, child.2.1, fuel, child.2.2, childRan⟩

private theorem completed_probe {sensor : Sensor limits} {rest : Code limits} {input : Board limits}
    (done : Completed (.require sensor rest) input) (passed : sees input sensor = true) :
    Completed rest input := by
  obtain ⟨output, actions, fuel, trace, ran⟩ := done
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    simp only [evaluate, passed, ↓reduceIte, bind, Option.bind, pure] at ran
    split at ran
    · contradiction
    · rename_i child childRan
      exact ⟨child.1, child.2.1, fuel, child.2.2, childRan⟩

private theorem completed_lookup {table : Table limits} {rest : Code limits}
    {input updated : Board limits} (done : Completed (.inferAt table rest) input)
    (written : fill table input = some updated) : Completed rest updated := by
  obtain ⟨output, actions, fuel, trace, ran⟩ := done
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    simp only [evaluate, written, bind, Option.bind, pure] at ran
    split at ran
    · contradiction
    · rename_i child childRan
      exact ⟨child.1, child.2.1, fuel, child.2.2, childRan⟩

private theorem sweep_enter {sensor : Sensor limits} {body rest : Code limits}
    {input : Board limits} (done : Completed (.sweep sensor body rest) input)
    (passed : sees input sensor = true) :
    ∃ output actions, Runs body input output actions ∧
      (output.2 = true → Completed (.sweep sensor body rest) output.1) := by
  obtain ⟨output, actions, fuel, trace, ran⟩ := done
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    simp only [evaluate, passed, ↓reduceIte, bind, Option.bind, pure] at ran
    split at ran
    · contradiction
    · rename_i child childRan
      refine ⟨child.1, child.2.1, ⟨fuel, child.2.2, childRan⟩, fun committed => ?_⟩
      simp only [committed, ↓reduceIte] at ran
      split at ran
      · contradiction
      · rename_i later laterRan
        exact ⟨later.1, later.2.1, fuel, later.2.2, laterRan⟩

private theorem sweep_exit {sensor : Sensor limits} {body rest : Code limits}
    {input : Board limits} (done : Completed (.sweep sensor body rest) input)
    (failed : sees input sensor = false) : Completed rest input := by
  obtain ⟨output, actions, fuel, trace, ran⟩ := done
  cases fuel with
  | zero => simp [evaluate] at ran
  | succ fuel =>
    simp only [evaluate, failed, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure] at ran
    split at ran
    · contradiction
    · rename_i child childRan
      exact ⟨child.1, child.2.1, fuel, child.2.2, childRan⟩

private theorem completed_sweep_head {scope : Board limits → Prop} {sensor : Sensor limits}
    {body rest : Code limits} {input : Board limits} (head : SweepHead scope sensor body input)
    (complete : ∀ board, scope board → Completed (.sweep sensor body rest) board) :
    Completed (.sweep sensor body rest) input := by
  induction head with
  | entry entered => exact complete _ entered
  | advance _ passed ran ih =>
    obtain ⟨output, _, actual, later⟩ := sweep_enter ih passed
    rw [runs_output_unique actual ran] at later
    exact later rfl

end Ink.Procedure

namespace Ink.Preparation

open SkillModel Procedure

variable {limits : Limits}

/-- Restrict mastery to procedures with a completed execution on some entry board. -/
def completing (mastered : Code limits → Prop) : Code limits → Prop :=
  fun code => mastered code ∧ ∃ board, Completed code board

private theorem trained_completing {mastered : Code limits → Prop} {key : Code limits}
    (trained : TrainedLookup mastered key) : TrainedLookup (completing mastered) key := by
  obtain ⟨table, rfl, nonempty, supported, source, learned, same⟩ := trained
  have rowExists : ∃ row, row ∈ table.rows := by
    cases rows : table.rows with
    | nil => exact (nonempty rows).elim
    | cons row tail => exact ⟨row, by simp⟩
  obtain ⟨row, member⟩ := rowExists
  obtain ⟨input, updated, _, _, written, _⟩ := supported row member
  have ran := standalone_lookup_runs written
  exact ⟨table, rfl, nonempty, supported, source,
    ⟨learned, input, _, _, (same _ _ _).mpr ran⟩, same⟩

/-- Every reuse in a derivation over completed entries has a mastered source with a completed run. -/
theorem Derives.completing {prices : Weights} {mastered : Code limits → Prop}
    {scope : Board limits → Prop} {code : Code limits} {work peak : Nat}
    (derivation : Derives prices mastered scope code work peak)
    (complete : ∀ board, scope board → Completed code board) :
    Derives prices (completing mastered) scope code work peak := by
  induction derivation with
  | stop => exact .stop
  | move _ ih =>
    apply Derives.move
    apply ih
    rintro board ⟨input, inScope, rfl⟩
    exact completed_move (complete input inScope)
  | probe _ ih =>
    exact .probe (ih fun board ⟨inScope, passed⟩ => completed_probe (complete board inScope) passed)
  | lookup built _ ih =>
    apply Derives.lookup
    · rcases built with raw | ⟨supported, assembled⟩
      · exact .inl raw
      exact .inr ⟨supported, Ink.transfer assembled fun _ size known =>
        .trained _ size (trained_completing known)⟩
    apply ih
    rintro board ⟨input, inScope, written⟩
    exact completed_lookup (complete input inScope) written
  | sweep _ _ childIH tailIH =>
    apply Derives.sweep
    · apply childIH
      rintro board ⟨head, passed⟩
      obtain ⟨output, actions, ran, _⟩ := sweep_enter (completed_sweep_head head complete) passed
      exact ⟨output, actions, ran⟩
    · exact tailIH fun _ ⟨head, failed⟩ => sweep_exit (completed_sweep_head head complete) failed
  | reuse invoked known _ ih =>
    obtain ⟨board, inScope⟩ := invoked
    obtain ⟨knownSource, knownLearned, equivalent⟩ := known
    have liveSource : ∃ input, Completed knownSource input := by
      obtain ⟨out, labels, composed⟩ := complete board inScope
      rcases runs_append.mp composed with ⟨_, first⟩ | ⟨middle, front, _, first, _, _⟩
      · exact ⟨board, out, labels, (equivalent _ _ _).mpr first⟩
      · exact ⟨board, (middle, true), front, (equivalent _ _ _).mpr first⟩
    exact .reuse ⟨board, inScope⟩ ⟨knownSource, ⟨knownLearned, liveSource⟩, equivalent⟩
      (ih fun _ reached => completed_after complete reached)

/-- Filtering out mastery with no completed executions preserves every achievable charge pair. -/
theorem Achievable.completing_iff {prices : Weights} {mastered : Code limits → Prop}
    {code : Code limits} {work peak : Nat} :
    Achievable prices (completing mastered) code work peak ↔ Achievable prices mastered code work peak := by
  constructor
  · intro achievable
    exact achievable.monotone fun _ known => known.1
  · rintro ⟨realization, same, derivation⟩
    exact ⟨realization, same, derivation.completing fun _ done => done⟩

end Ink.Preparation
