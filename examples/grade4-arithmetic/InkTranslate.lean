import InkProcedure

/-! Translation of an Ink board and its execution trace. -/

set_option autoImplicit false

namespace Grade4.InkTranslate
open Ink Ink.Procedure
variable {bound : Limits}

/-- Shift both the marks and the cursor by the same displacement. -/
def translate (east north : Int) (board : Board bound) : Board bound :=
  ⟨fun (x,y) => board.ink (x-east,y-north), (board.pos.1+east,board.pos.2+north)⟩

@[simp] theorem sample_translate (east north : Int) (board : Board bound) (port : Offset bound) :
    sample (translate east north board) port = sample board port := by
  simp only [sample, translate, shift]
  congr 1
  exact Prod.ext (by omega) (by omega)

private theorem translate_move (east north : Int) (board : Board bound) (step : UnitStep) :
    translate east north {board with pos := shift board.pos step.val} =
      {translate east north board with pos := shift (translate east north board).pos step.val} := by
  simp [translate, shift, Int.add_right_comm]

private theorem translate_sees (east north : Int) (board : Board bound) (sensor : Sensor bound) :
    sees (translate east north board) sensor = sees board sensor := by
  cases sensor <;> simp [sees]

private def put (board : Board bound) (port : Offset bound) (glyph : Glyph bound) : Board bound :=
  {board with ink := fun site => if site = shift board.pos port.val then some glyph else board.ink site}

private theorem translate_put (east north : Int) (board : Board bound)
    (port : Offset bound) (glyph : Glyph bound) :
    translate east north (put board port glyph) =
      put (translate east north board) port glyph := by
  simp only [translate, put, Board.mk.injEq, and_true]
  funext site
  obtain ⟨x,y⟩ := site
  simp only [shift, Prod.mk.injEq]
  have same : (x-east = board.pos.1+port.val.1 ∧ y-north = board.pos.2+port.val.2) ↔
      (x = board.pos.1+east+port.val.1 ∧ y = board.pos.2+north+port.val.2) := by omega
  by_cases point : x = board.pos.1+east+port.val.1 ∧ y = board.pos.2+north+port.val.2
  · rw [ite_eq_left (same.mpr point), ite_eq_left point]
  · rw [ite_eq_right (fun h => point (same.mp h)), ite_eq_right point]

private theorem translate_fill (east north : Int) (board : Board bound) (table : Recollection bound) :
    fill table (translate east north board) = (fill table board).map (translate east north) := by
  have sameSample : sample (translate east north board) = sample board :=
    funext (sample_translate _ _ _)
  simp only [fill, sameSample, bind, Option.bind, guard, pure]
  cases sample board table.target with
  | some value => simp [failure]
  | none =>
    simp only [Option.isNone_none, ite_true]
    cases table.inputs.mapM (sample board) with
    | none => rfl
    | some cue =>
      dsimp only
      cases agreed : unanimous ((table.items.filter fun row => cue == row.2).map Prod.fst) with
      | none => rfl
      | some glyph =>
        exact congrArg some (translate_put east north board table.target glyph).symm

private def translateResult (east north : Int) :
    (Board bound × Bool) × SkillModel.Trace (Code bound) →
    (Board bound × Bool) × SkillModel.Trace (Code bound) :=
  fun ((board,commit),trace) => ((translate east north board,commit),trace)

/-- Translation preserves the exact execution trace, including movement and lookup charges. -/
theorem translate_eval (east north : Int) (fuel : Nat) (code : Code bound) (board : Board bound) :
    eval fuel code (translate east north board) =
      (eval fuel code board).map (translateResult east north) := by
  induction fuel generalizing code board with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | stop => rfl
    | move step rest =>
      simp only [eval, ← translate_move, ih]
      cases eval fuel rest {board with pos := shift board.pos step.val} with
      | none => rfl
      | some result => obtain ⟨⟨_,_⟩,_⟩ := result; rfl
    | inferAt table rest =>
      simp only [eval, translate_fill]
      cases filled : fill table board with
      | none => rfl
      | some updated =>
        simp only [Option.map_some, bind, Option.bind, ih]
        cases eval fuel rest updated with
        | none => rfl
        | some result => obtain ⟨⟨_,_⟩,_⟩ := result; rfl
    | require sensor rest =>
      rw [eval, eval, translate_sees]
      cases sees board sensor with
      | false => rfl
      | true =>
        simp only [ite_true, ih]
        cases eval fuel rest board with
        | none => rfl
        | some result => obtain ⟨⟨_,_⟩,_⟩ := result; rfl
    | sweep sensor body rest =>
      rw [eval, eval, translate_sees]
      cases sees board sensor with
      | false =>
        simp only [Bool.false_eq_true, ite_false, ih]
        cases eval fuel rest board with
        | none => rfl
        | some result => obtain ⟨⟨_,_⟩,_⟩ := result; rfl
      | true =>
        simp only [ite_true, ih]
        cases eval fuel body board with
        | none => rfl
        | some result =>
          obtain ⟨⟨returned,committed⟩,trace⟩ := result
          cases committed with
          | false => rfl
          | true =>
            simp only [Option.map_some, translateResult, bind, Option.bind, ite_true, ih]
            cases eval fuel (.sweep sensor body rest) returned with
            | none => rfl
            | some result => obtain ⟨⟨_,_⟩,_⟩ := result; rfl

private def translateLabelledResult (east north : Int) :
    (Board bound × Bool) × List (Action bound) × SkillModel.Trace (Code bound) →
    (Board bound × Bool) × List (Action bound) × SkillModel.Trace (Code bound) :=
  fun ((board,commit),actions,trace) => ((translate east north board,commit),actions,trace)

/-- Translation preserves the exact execution trace, including movement and lookup charges. -/
theorem translate_evaluate (east north : Int) (fuel : Nat) (code : Code bound) (board : Board bound) :
    evaluate fuel code (translate east north board) =
      (evaluate fuel code board).map (translateLabelledResult east north) := by
  induction fuel generalizing code board with
  | zero => rfl
  | succ fuel ih =>
    cases code with
    | stop => rfl
    | move step rest =>
      simp only [evaluate, ← translate_move, ih]
      cases evaluate fuel rest {board with pos := shift board.pos step.val} with
      | none => rfl
      | some result => obtain ⟨⟨_,_⟩,_,_⟩ := result; rfl
    | inferAt table rest =>
      simp only [evaluate, translate_fill]
      cases filled : fill table board with
      | none => rfl
      | some updated =>
        simp only [Option.map_some, bind, Option.bind, ih, sample_translate]
        cases evaluate fuel rest updated with
        | none => rfl
        | some result => obtain ⟨⟨_,_⟩,_,_⟩ := result; rfl
    | require sensor rest =>
      rw [evaluate, evaluate, translate_sees]
      cases sees board sensor with
      | false => rfl
      | true =>
        simp only [ite_true, ih]
        cases evaluate fuel rest board with
        | none => rfl
        | some result => obtain ⟨⟨_,_⟩,_,_⟩ := result; rfl
    | sweep sensor body rest =>
      rw [evaluate, evaluate, translate_sees]
      cases sees board sensor with
      | false =>
        simp only [Bool.false_eq_true, ite_false, ih]
        cases evaluate fuel rest board with
        | none => rfl
        | some result => obtain ⟨⟨_,_⟩,_,_⟩ := result; rfl
      | true =>
        simp only [ite_true, ih]
        cases evaluate fuel body board with
        | none => rfl
        | some result =>
          obtain ⟨⟨returned,committed⟩,actions,trace⟩ := result
          cases committed with
          | false => rfl
          | true =>
            simp only [Option.map_some, translateLabelledResult, bind, Option.bind, ite_true, ih]
            cases evaluate fuel (.sweep sensor body rest) returned with
            | none => rfl
            | some result => obtain ⟨⟨_,_⟩,_,_⟩ := result; rfl

theorem translate_runs_exact (east north : Int) {code : Code bound} {input output : Board bound}
    {commit : Bool} {actions : List (Action bound)}
    (worked : Runs code input (output,commit) actions) :
    Runs code (translate east north input) (translate east north output,commit) actions := by
  obtain ⟨fuel,trace,worked⟩ := worked
  refine ⟨fuel, trace, ?_⟩
  rw [translate_evaluate, worked]
  rfl

theorem translate_runs (east north : Int) {code : Code bound} {input output : Board bound}
    {commit : Bool} {actions : List (Action bound)}
    (worked : Runs code input (output,commit) actions) :
    ∃ relocatedActions, Runs code (translate east north input)
      (translate east north output,commit) relocatedActions := by
  obtain ⟨fuel,trace,worked⟩ := worked
  have projected := eval_iff_exists_actions.mpr ⟨actions,worked⟩
  obtain ⟨actual, ran⟩ := eval_iff_exists_actions.mp
    (show eval fuel code (translate east north input) = some ((translate east north output,commit),trace) by
      rw [translate_eval, projected]
      rfl)
  exact ⟨actual,fuel,trace,ran⟩

theorem translate_inverse (east north : Int) (board : Board bound) :
    translate east north (translate (-east) (-north) board) = board := by
  cases board with
  | mk ink pos =>
    simp only [translate, Board.mk.injEq]
    constructor
    · funext site
      obtain ⟨x,y⟩ := site
      apply congrArg ink
      exact Prod.ext (by omega) (by omega)
    · exact Prod.ext (by omega) (by omega)

end Grade4.InkTranslate
