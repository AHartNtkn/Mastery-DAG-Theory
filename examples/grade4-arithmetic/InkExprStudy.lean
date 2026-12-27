import InkExpr
import InkReductionStudy

/-! Preparation of the four literal arithmetic calls inside expression evaluation.

Reference-evaluator specimens consumed 5,790 execution ticks for `2 + 3`
and 19,970 for `(6 × 2) ÷ 3`. These execution counts exclude open-cue
retrieval. The study charge prices the four transport branches and their
shared arithmetic kernels once in the written outline.
-/

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

namespace Grade4.InkExpr
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkReduction (scheduled cost prepares append_assoc append_stop)

def arithmeticKernel : Operator → Code limits
  | .add => InkDecimal.program
  | .subtract => InkSubtract.program
  | .multiply => InkMultiply.program
  | .divide => InkDivide.program


def operatorBlocks (op : Operator) (suffix : Code limits) : List (Code limits × Bool) :=
  match op with
  | .add => [(seq [gather (depositAddend false false), gather (depositAddend true false),
      walkBy north 20, InkReduction.stampAt (offset 0 2) 0],false),
      (arithmeticKernel op,true),(append recoverSum suffix,false)]
  | .subtract => [(seq [gather (depositAddend false true), gather (depositAddend true true),
      walkBy north 20],false),(arithmeticKernel op,true),(append recoverSum suffix,false)]
  | .multiply => [(seq [gather depositMultiplier, gather depositMultiplicand, walkBy north 20],false),
      (arithmeticKernel op,true),(append recoverProduct suffix,false)]
  | .divide => [(divideSetup,false),(arithmeticKernel op,true),(append divideFinish suffix,false)]

theorem operator_shape (op : Operator) (suffix : Code limits) :
    scheduled (operatorBlocks op suffix) = append (handler op) suffix := by
  cases op <;> simp [operatorBlocks,scheduled,handler,arithmeticKernel,
    addSubtract,horizontalKernel,multiply,divide,seq,append_assoc,append_stop]

/-- Reuse charges the entire arithmetic outline, and study of each actual
transport prefix and suffix stays charged at the reached scope. -/
theorem operator_prepares {mastered : Code limits → Prop} (op : Operator)
    (suffix : Code limits) (scope : Board limits → Prop)
    (known : Available mastered (arithmeticKernel op))
    (input output : Board limits) (actions : List (Action limits)) (entry : scope input)
    (ran : Runs (append (handler op) suffix) input (output,true) actions) :
    Derives weights mastered scope (append (handler op) suffix)
      (cost (operatorBlocks op suffix)).1 (cost (operatorBlocks op suffix)).2 := by
  have available (code : Code limits) (member : (code,true) ∈ operatorBlocks op suffix) :
      Available mastered code := by
    cases op <;> simp [operatorBlocks] at member <;> exact member ▸ known
  exact operator_shape op suffix ▸ prepares (operatorBlocks op suffix) available scope input output actions
    entry (by rwa [operator_shape])


def tokenHandler (token : Token) : Code limits :=
  append (handleToken handler token) (walkBy north 1)

def routeSensor (token : Token) : Sensor limits := .isGlyph instruction (tokenGlyph token)

def enteredHandler (scope : Board limits → Prop) (token : Token) : Board limits → Prop :=
  fun b => SweepHead scope (routeSensor token) (tokenHandler token) b ∧ sees b (routeSensor token) = true

def afterHandler (scope : Board limits → Prop) (token : Token) : Board limits → Prop :=
  fun b => SweepHead scope (routeSensor token) (tokenHandler token) b ∧ sees b (routeSensor token) = false

def DispatchWitnesses : List Token → (Board limits → Prop) → Prop
  | [], _ => True
  | token :: rest, scope =>
    (match token with
    | .literal _ => True
    | .operator _ => ∃ input output actions,
        enteredHandler scope token input ∧ Runs (tokenHandler token) input (output,true) actions) ∧
      DispatchWitnesses rest (afterHandler scope token)

def handlerCharge (token : Token) : Nat × Nat :=
  match token with
  | .literal _ => InkDivide.coldCharge (tokenHandler token)
  | .operator op => cost (operatorBlocks op (append finish (walkBy north 1)))

def dispatchCharge (tokens : List Token) (rest : Code limits) : Nat × Nat :=
  match tokens with
  | [] => InkDivide.coldCharge rest
  | token :: tail =>
    let body := tokenHandler token
    let sensor := routeSensor token
    let first := handlerCharge token
    let later := dispatchCharge tail rest
    ((test sensor body).ticks + 1 + first.1 + (resumeAt sensor body).ticks + later.1,
      max 2 (max (heldBodyPeak weights body first.2) later.2))

private theorem handler_prepares {mastered : Code limits → Prop}
    (known : ∀ op, Available mastered (arithmeticKernel op)) (token : Token)
    (scope : Board limits → Prop)
    (witness : match token with
      | .literal _ => True
      | .operator _ => ∃ input output actions,
          enteredHandler scope token input ∧ Runs (tokenHandler token) input (output,true) actions) :
    Derives weights mastered (enteredHandler scope token) (tokenHandler token)
      (handlerCharge token).1 (handlerCharge token).2 := by
  cases token with
  | literal => exact InkDivide.derives_cold _ _
  | operator op =>
    obtain ⟨input,out,actions,entry,executed⟩ := witness
    have shape : tokenHandler (.operator op) = append (handler op) (append finish (walkBy north 1)) := by
      simp [tokenHandler,handleToken,append_assoc]
    rw [shape]
    exact operator_prepares op _ _ (known op) input out actions entry (by simpa [shape] using executed)

theorem dispatch_prepares {mastered : Code limits → Prop}
    (known : ∀ op, Available mastered (arithmeticKernel op))
    (tokens : List Token) (scope : Board limits → Prop)
    (witnesses : DispatchWitnesses tokens scope) (rest : Code limits) :
    Derives weights mastered scope (append (dispatchCases handler tokens) rest)
      (dispatchCharge tokens rest).1 (dispatchCharge tokens rest).2 := by
  induction tokens generalizing scope with
  | nil => exact InkDivide.derives_cold _ _
  | cons token tokens ih =>
    exact .sweep (handler_prepares known token scope witnesses.1) (ih _ witnesses.2)

def instructionScope : Board limits → Prop :=
  fun b => SweepHead (Completed program) (.occupied tokenPort) (stepToken handler) b ∧
    sees b (.occupied tokenPort) = true

def tokenReturn : Code limits := seq [walkBy south 1,nextToken]

def programCharge : Nat × Nat :=
  let body := stepToken handler
  let sensor : Sensor limits := .occupied tokenPort
  let child := dispatchCharge tokenCases tokenReturn
  let select := InkDivide.coldCharge selectResult
  ((test sensor body).ticks + 1 + child.1 + (resumeAt sensor body).ticks + select.1,
    max 2 (max (heldBodyPeak weights body child.2) select.2))

theorem program_prepares {mastered : Code limits → Prop}
    (known : ∀ op, Available mastered (arithmeticKernel op))
    (witnesses : DispatchWitnesses tokenCases instructionScope) :
    Achievable weights mastered program programCharge.1 programCharge.2 := by
  refine ⟨program,.refl _,?_⟩
  exact .sweep (dispatch_prepares known tokenCases instructionScope witnesses tokenReturn)
    (InkDivide.derives_cold _ _)


def operatorSpecimen (op : Operator) : EvalExprInput :=
  match op with
  | .add => ⟨.add (.literal 2) (.literal 2),⟨4,.add (.literal _) (.literal _)⟩⟩
  | .subtract => ⟨.subtract (.literal 2) (.literal 2),⟨0,.subtract (.literal _) (.literal _) (by decide)⟩⟩
  | .multiply => ⟨.multiply (.literal 2) (.literal 2),⟨4,.multiply (.literal _) (.literal _)⟩⟩
  | .divide => ⟨.divide (.literal 2) (.literal 2),⟨1,.divide (.literal _) (.literal _) (by decide) (by decide)⟩⟩

private def literalStep (b : Board limits) : Board limits :=
  ((eval 400 (stepToken handler) b).map (fun r => r.1.1)).getD b

def operatorBoard (op : Operator) : Board limits :=
  literalStep (literalStep (display (operatorSpecimen op)))

private theorem acceptedEval (code : Code limits) (input : Board limits) (fuel : Nat)
    (success : (eval fuel code input).map (fun r => r.1.2) = some true) :
    ∃ actions, Runs code input
      (((eval fuel code input).map (fun r => r.1.1)).getD input,true) actions := by
  cases found : eval fuel code input with
  | none => simp [found] at success
  | some observed =>
    obtain ⟨⟨out,accepted⟩,trace⟩ := observed
    have committed : accepted = true := by simpa [found] using success
    subst accepted
    obtain ⟨actions,evaluated⟩ := eval_iff_exists_actions.mp found
    exact ⟨actions,by simpa [found] using (show Runs code input (out,true) actions from ⟨fuel,trace,evaluated⟩)⟩

theorem operatorBoard_scope (op : Operator)
    (completed : Completed program (display (operatorSpecimen op))) :
    instructionScope (operatorBoard op) ∧
      sample (operatorBoard op) instruction = some (tokenGlyph (.operator op)) := by
  let first := display (operatorSpecimen op)
  let second := literalStep first
  have step1 : ∃ acts, Runs (stepToken handler) first (second,true) acts :=
    acceptedEval _ _ 400 (by cases op <;> decide +kernel)
  have step2 : ∃ acts, Runs (stepToken handler) second (operatorBoard op,true) acts :=
    acceptedEval _ _ 400 (by cases op <;> decide +kernel)
  have seen1 : sees first (.occupied tokenPort) = true := by cases op <;> decide +kernel
  have seen2 : sees second (.occupied tokenPort) = true := by cases op <;> decide +kernel
  obtain ⟨acts1,ran1⟩ := step1
  obtain ⟨acts2,ran2⟩ := step2
  exact ⟨⟨.advance (.advance (.entry completed) seen1 ran1) seen2 ran2,
    by cases op <;> decide +kernel⟩,by cases op <;> decide +kernel⟩


private theorem actualHandler (op : Operator) :
    ∃ output actions, Runs (tokenHandler (.operator op)) (operatorBoard op) (output,true) actions := by
  obtain ⟨actions,ran⟩ := acceptedEval (tokenHandler (.operator op)) (operatorBoard op) 2000
    (by cases op <;> decide +kernel)
  exact ⟨_,actions,ran⟩

theorem dispatch_witnesses
    (completed : ∀ op, Completed program (display (operatorSpecimen op))) :
    DispatchWitnesses tokenCases instructionScope := by
  have cover (tokens : List Token) (scope : Board limits → Prop) (distinct : tokens.Nodup)
      (arrival : ∀ op, .operator op ∈ tokens → scope (operatorBoard op)) :
      DispatchWitnesses tokens scope := by
    induction tokens generalizing scope with
    | nil => trivial
    | cons token rest ih =>
      have nodup := List.nodup_cons.mp distinct
      refine ⟨?_,ih _ nodup.2 ?_⟩
      · cases token with
        | literal => trivial
        | operator op =>
          obtain ⟨out,acts,ran⟩ := actualHandler op
          have seen := (operatorBoard_scope op (completed op)).2
          refine ⟨operatorBoard op,out,acts,⟨.entry (arrival op (by simp)),?_⟩,ran⟩
          simp [routeSensor,sees,seen]
      · intro op member
        have neq : token ≠ .operator op := fun same => nodup.1 (same ▸ member)
        have seen := (operatorBoard_scope op (completed op)).2
        refine ⟨.entry (arrival op (.tail _ member)),?_⟩
        have diff : tokenGlyph (.operator op) ≠ tokenGlyph token := by
          cases token with
          | literal n =>
            rw [show tokenGlyph (.literal n) = (10 : Glyph limits) by rfl]
            cases op <;> decide
          | operator other =>
            cases op <;> cases other <;> first | exact (neq rfl).elim | decide
        simp [routeSensor,sees,seen,diff]
  exact cover _ _ (by decide) (fun op _ => (operatorBoard_scope op (completed op)).1)

theorem study_after_arithmetic {mastered : Code limits → Prop}
    (known : ∀ op, Available mastered (arithmeticKernel op))
    (completed : ∀ op, Completed program (display (operatorSpecimen op))) :
    Achievable weights mastered program programCharge.1 programCharge.2 :=
  program_prepares known (dispatch_witnesses completed)


theorem expression_after_arithmetic {mastered : Code limits → Prop}
    (addition : Available mastered InkDecimal.program)
    (subtraction : Available mastered InkSubtract.program)
    (multiplication : Available mastered InkMultiply.program)
    (division : Available mastered InkDivide.program)
    (completed : ∀ op, Completed program (display (operatorSpecimen op))) :
    Achievable weights mastered program programCharge.1 programCharge.2 :=
  study_after_arithmetic (fun op => match op with
    | .add => addition
    | .subtract => subtraction
    | .multiply => multiplication
    | .divide => division) completed

end Grade4.InkExpr
