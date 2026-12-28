import InkDivide

/-! Preparation for the visible division algorithm at the decimal unit prices. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkDivide
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

/-- Work and peak when each instruction is prepared from its written outline. -/
def coldCharge : Code limits → Nat × Nat
  | .stop => (0, 0)
  | .move _ rest => (1 + (coldCharge rest).1, (coldCharge rest).2)
  | .require _ rest => (3 + (coldCharge rest).1, max 2 (coldCharge rest).2)
  | .inferAt table rest =>
    (table.inputs.length + 2 + max 1 table.items.length + (coldCharge rest).1,
      max (table.inputs.length + 1 + max 1 table.items.length) (coldCharge rest).2)
  | .sweep _ body rest =>
    (1 + (3 + (coldCharge body).1) + (coldCharge rest).1,
      max 2 (max (heldBodyPeak weights body (coldCharge body).2) (coldCharge rest).2))

theorem derives_cold {mastered : Code limits → Prop} (code : Code limits)
    (scope : Board limits → Prop) :
    Derives weights mastered scope code (coldCharge code).1 (coldCharge code).2 := by
  induction code generalizing scope with
  | stop => exact .stop
  | move _ _ ih => exact .move (ih _)
  | require _ _ ih => exact .probe (ih _)
  | inferAt _ _ ih => simpa [coldCharge, weights, Ink.lookup, descriptionSize] using
      (show Derives weights mastered scope (.inferAt _ _) _ _ from
        .lookup (ih _))
  | sweep sensor body rest bodyIH restIH =>
    have derived := Derives.sweep (prices := weights) (mastered := mastered) (scope := scope)
      (sensor := sensor) (body := body) (rest := rest) (bodyIH _) (restIH _)
    simpa [coldCharge, weights, test, resumeAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using derived

theorem division_cold {mastered : Code limits → Prop} :
    Achievable weights mastered program (coldCharge program).1 (coldCharge program).2 :=
  ⟨program, Equivalent.refl _, derives_cold _ _⟩

private abbrev outer : Sensor limits := .occupied unread
private abbrev inner : Sensor limits := .occupied flag

private def exampleInput : DivmodInput := (1, ⟨1, by decide⟩)

private theorem example_completion (code : Code limits) (fuel : Nat)
    (existsRun : (eval fuel code (display exampleInput)).isSome = true) :
    Completed code (display exampleInput) := by
  obtain ⟨⟨output, trace⟩, ran⟩ := Option.isSome_iff_exists.mp existsRun
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  exact ⟨output, actions, ⟨fuel, trace, labelled⟩⟩

private theorem input_completes : Completed program (display exampleInput) :=
  example_completion program 180 (by decide +kernel)

private theorem example_bring_down :
    ∃ next actions, Runs bringDown (display exampleInput) (next, true) actions ∧
      sees next inner = true := by
  let success := (eval 100 bringDown (display exampleInput)).map fun result =>
    result.1.2 && sees result.1.1 inner
  have worked : success = some true := by decide +kernel
  unfold success at worked
  cases execution : eval 100 bringDown (display exampleInput) with
  | none => simp [execution] at worked
  | some result =>
    obtain ⟨⟨next, committed⟩, trace⟩ := result
    have committedAndFlag : committed = true ∧ sees next inner = true := by
      simpa [execution] using worked
    obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp execution
    exact ⟨next, actions, committedAndFlag.1 ▸ ⟨100, trace, labelled⟩, committedAndFlag.2⟩

/-- Study the loaded-band kernel from its written outline. -/
theorem accumulate_cold {mastered : Code limits → Prop} :
    Achievable weights mastered accumulate 588 109 :=
  ⟨accumulate, Equivalent.refl _, derives_cold _ _⟩

/-- Reuse the mastered kernel before the final readout-width scan. -/
theorem division_after_accumulate {mastered : Code limits → Prop}
    (known : Available mastered accumulate) :
    Achievable weights mastered program 220 6 :=
  ⟨program, Equivalent.refl _,
    .reuse ⟨display exampleInput, input_completes⟩ known
      (derives_cold (Code.sweep hasColumn (.move east .stop) .stop) _)⟩

private theorem committed_sweep_head {scope : Board limits → Prop} {sensor : Sensor limits}
    {body rest : Code limits} {input output : Board limits} {trace : SkillModel.Trace (Code limits)}
    (fuel : Nat) (head : SweepHead scope sensor body input)
    (ran : eval fuel (.sweep sensor body rest) input = some ((output,true),trace)) :
    ∃ board remaining tail, SweepHead scope sensor body board ∧ sees board sensor = false ∧
      eval remaining rest board = some ((output,true),tail) := by
  induction fuel generalizing input trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases observed : sees input sensor with
    | false =>
      cases last : eval fuel rest input with
      | none => simp [eval, observed, last, bind, Option.bind] at ran
      | some finished =>
        rcases finished with ⟨⟨board, ok⟩, tail⟩
        have result : board = output ∧ ok = true := by
          simpa [eval, observed, last, bind, Option.bind, pure] using
            congrArg (Option.map Prod.fst) ran
        exact ⟨input, fuel, tail, head, observed, by simpa [result.1, result.2] using last⟩
    | true =>
      cases first : eval fuel body input with
      | none => simp [eval, observed, first, bind, Option.bind] at ran
      | some finished =>
        rcases finished with ⟨⟨middle, ok⟩, account⟩
        cases ok with
        | false => simp [eval, observed, first, bind, Option.bind, pure] at ran
        | true =>
          obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp first
          have nextHead := SweepHead.advance head observed ⟨fuel, account, labelled⟩
          cases next : eval fuel (.sweep sensor body rest) middle with
          | none => simp [eval, observed, first, next, bind, Option.bind] at ran
          | some result =>
            rcases result with ⟨⟨board, ok⟩, tail⟩
            have identifies : board = output ∧ ok = true := by
              simpa [eval, observed, first, next, bind, Option.bind, pure] using
                congrArg (Option.map Prod.fst) ran
            exact ih nextHead (by simpa [identifies.1, identifies.2] using next)

/-- Prepare a prefix cold and use a suffix prepared at a witnessed arrival. -/
theorem cold_before_witness {mastered : Code limits → Prop}
    (front suffix : Code limits) (scope : Board limits → Prop)
    (input output : Board limits) (fuel : Nat) (trace : SkillModel.Trace (Code limits))
    (entry : scope input) (ran : eval fuel front input = some ((output,true),trace))
    (work peak : Nat)
    (tail : ∀ arrived : Board limits → Prop, arrived output →
      Derives weights mastered arrived suffix work peak) :
    Derives weights mastered scope (append front suffix)
      ((coldCharge front).1 + work) (max (coldCharge front).2 peak) := by
  induction front generalizing scope input fuel trace with
  | stop =>
    cases fuel with
    | zero => simp [eval] at ran
    | succ fuel =>
      have equal : input = output := by simpa [eval] using congrArg (Option.map (fun r => r.1.1)) ran
      simpa [coldCharge, append] using tail scope (equal ▸ entry)
  | move step rest ih =>
    cases fuel with
    | zero => simp [eval] at ran
    | succ fuel =>
      let next := { input with pos := shift input.pos step.val }
      have moved : next = { input with pos := shift input.pos step.val } := rfl
      cases restRan : eval fuel rest next with
      | none =>
        simp [eval, ← moved, restRan, bind, Option.bind] at ran
      | some result =>
        rcases result with ⟨⟨board, ok⟩, account⟩
        have equal : board = output ∧ ok = true := by
          simpa [eval, ← moved, restRan, bind, Option.bind, pure] using
            congrArg (Option.map Prod.fst) ran
        have ready := ih (fun board => ∃ origin, scope origin ∧
            board = { origin with pos := shift origin.pos step.val }) next fuel account ⟨input, entry, rfl⟩
          (by simpa [equal.1,equal.2] using restRan)
        simpa [append, coldCharge, weights, Ink.walk, Nat.add_assoc] using (Derives.move (step := step) ready)
  | require sensor rest ih =>
    cases fuel with
    | zero => simp [eval] at ran
    | succ fuel =>
      cases seen : sees input sensor with
      | false => simp [eval, seen] at ran
      | true =>
        cases restRan : eval fuel rest input with
        | none => simp [eval, seen, restRan, bind, Option.bind] at ran
        | some result =>
          rcases result with ⟨⟨board, ok⟩, account⟩
          have equal : board = output ∧ ok = true := by
            simpa [eval, seen, restRan, bind, Option.bind, pure] using
              congrArg (Option.map Prod.fst) ran
          have ready := ih (fun board => scope board ∧ sees board sensor = true) input fuel account ⟨entry, seen⟩ (by simpa [equal.1,equal.2] using restRan)
          simpa [append, coldCharge, weights, Ink.probe, Nat.add_assoc, Nat.max_assoc] using (Derives.probe (sensor := sensor) ready)
  | inferAt table rest ih =>
    cases fuel with
    | zero => simp [eval] at ran
    | succ fuel =>
      cases filled : fill table input with
      | none => simp [eval, filled, bind, Option.bind] at ran
      | some updated =>
        cases restRan : eval fuel rest updated with
        | none => simp [eval, filled, restRan, bind, Option.bind] at ran
        | some result =>
          rcases result with ⟨⟨board, ok⟩, account⟩
          have equal : board = output ∧ ok = true := by
            simpa [eval, filled, restRan, bind, Option.bind, pure] using
              congrArg (Option.map Prod.fst) ran
          have ready := ih (fun board => ∃ source, scope source ∧ fill table source = some board)
            updated fuel account ⟨input, entry, filled⟩
            (by simpa [equal.1,equal.2] using restRan)
          have charged := Derives.lookup (recollection := table) ready
          simpa [append, coldCharge, weights, Ink.lookup, descriptionSize, Nat.add_assoc, Nat.max_assoc] using charged
  | sweep sensor body rest _ ih =>
    obtain ⟨arrival, remaining, account, lastHead, notSeen, ended⟩ :=
      committed_sweep_head fuel (.entry entry) ran
    have ready := ih (fun board => SweepHead scope sensor body board ∧ sees board sensor = false)
      arrival remaining account ⟨lastHead,notSeen⟩ ended
    have charged := Derives.sweep (sensor := sensor)
      (derives_cold (mastered := mastered) body _) ready
    simpa [append, coldCharge, weights, test, resumeAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.max_assoc]
      using charged


/-- Inline the division kernel, reusing subtraction at a witnessed trial. -/
theorem accumulate_then_derives_after_subtraction {mastered : Code limits → Prop}
    (known : Available mastered InkSubtract.program) (scope : Board limits → Prop)
    (suffix : Code limits) (input middle : Board limits) (atEntry : scope input)
    (hasDigit : sees input outer = true) (fuel : Nat) (trace : SkillModel.Trace (Code limits))
    (brought : eval fuel bringDown input = some ((middle,true),trace)) (hasTrial : sees middle inner = true) :
    Derives weights mastered scope (append accumulate suffix)
      (398 + (coldCharge suffix).1) (max 20 (coldCharge suffix).2) := by
  let active : Board limits → Prop :=
    fun board => SweepHead scope outer quotientDigit board ∧ sees board outer = true
  have activeEntry : active input := ⟨.entry atEntry, hasDigit⟩
  have digitDerivation := cold_before_witness bringDown (.sweep inner trial .stop) active
    input middle fuel trace activeEntry brought 258 18
    (fun arrived entered => by
      have here : ∃ board, SweepHead arrived inner trial board ∧ sees board inner = true :=
        ⟨middle, .entry entered, hasTrial⟩
      exact .sweep (.reuse here known (derives_cold afterSubtraction _)) .stop)
  change Derives weights mastered active quotientDigit 394 18 at digitDerivation
  have combined := Derives.sweep digitDerivation (derives_cold (mastered := mastered) suffix _)
  change Derives weights mastered scope (.sweep outer quotientDigit suffix)
    (398 + (coldCharge suffix).1) (max 20 (coldCharge suffix).2)
  have bodyPeak : heldBodyPeak weights quotientDigit 18 = 20 := by decide +kernel
  rw [bodyPeak] at combined
  simpa [weights, test, resumeAt, ← Nat.max_assoc] using combined

private theorem example_bring_eval :
    ∃ middle fuel trace, eval fuel bringDown (display exampleInput) = some ((middle,true),trace) ∧
      sees middle inner = true := by
  obtain ⟨middle, actions, ⟨fuel, trace, ran⟩, seen⟩ := example_bring_down
  have erased := congrArg (Option.map (fun result : (Board limits × Bool) × List (Action limits) ×
    SkillModel.Trace (Code limits) => (result.1, result.2.2))) ran
  rw [evaluate_forget] at erased
  exact ⟨middle, fuel, trace, erased, seen⟩

/-- Study the kernel after learning subtraction, without a separate bring-down vertex. -/
theorem accumulate_after_subtraction {mastered : Code limits → Prop}
    (known : Available mastered InkSubtract.program) : Achievable weights mastered accumulate 398 20 := by
  obtain ⟨middle, fuel, trace, ran, seen⟩ := example_bring_eval
  exact ⟨accumulate, Equivalent.refl _,
    accumulate_then_derives_after_subtraction known (Completed accumulate) .stop _ middle
      (example_completion accumulate 180 (by decide +kernel)) (by decide +kernel) fuel trace ran seen⟩

/-- Without a separate kernel vertex, the division program can still reuse subtraction. -/
theorem division_after_subtraction {mastered : Code limits → Prop}
    (known : Available mastered InkSubtract.program) : Achievable weights mastered program 403 20 := by
  obtain ⟨middle, fuel, trace, ran, seen⟩ := example_bring_eval
  exact ⟨program, Equivalent.refl _,
    accumulate_then_derives_after_subtraction known (Completed program)
      (.sweep hasColumn (.move east .stop) .stop) _ middle
      input_completes (by decide +kernel) fuel trace ran seen⟩

end Grade4.InkDivide
