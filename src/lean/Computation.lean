import Order
import TaskContract

open Order Contracts

namespace Computation

variable {K State Local Display Output Control Action Reply Observation : Type}

/-- A reply is `inl`, a crash is `inr none`, and a submission is `inr (some output)`. -/
abbrev Signal (Reply Output : Type) := Sum Reply (Option Output)

/-! `Program.act`, `Program.upd`, and `Basis.mount` are uncosted semantic functions outside
`Basis.meter`. An external audit must verify effectiveness, bounded control state, and
honest mount initialization. -/

/-- The primitives available to a program, with their input access and cost meter. -/
structure Basis (K State Local Display Output Action Reply : Type) where
  Input : Type
  mount : State → Display → Local
  access : Display → Action → Input
  exec : Input → State → Local → Action → Signal Reply Output × State × Local
  meter : Input → State → Local → Action → K

/-- A controller that selects an action and updates its control state from a reply. -/
structure Program (Control Action Reply : Type) where
  entry : Control
  act : Control → Action
  upd : Control → Reply → Control

variable (basis : Basis K State Local Display Output Action Reply) (program : Program Control Action Reply)

/-- Execute and meter one action using the same accessed input and starting state. -/
def Basis.step (input : Display) (configuration : State × Local) (action : Action) :=
  let accessed := basis.access input action
  let result := basis.exec accessed configuration.1 configuration.2 action
  (result.1, result.2, basis.meter accessed configuration.1 configuration.2 action)

/-- An action cannot distinguish inputs with equal accessed data. -/
theorem localAccess {input otherInput : Display} (configuration : State × Local) (action : Action)
    (sameAccess : basis.access input action = basis.access otherInput action) :
    basis.step input configuration action = basis.step otherInput configuration action := by
  rw [Basis.step, Basis.step, sameAccess]

/-- A finite execution prefix or terminal execution with events and per-action costs. -/
inductive Run (input : Display) :
    Control → State × Local → List (Action × Signal Reply Output) →
      Sum Control (Option Output) → State × Local → List K → Prop
  | cut {control configuration} : Run input control configuration [] (.inl control) configuration []
  | stop {control configuration output finalConfig charge} :
      basis.step input configuration (program.act control) = (.inr output, finalConfig, charge) →
      Run input control configuration [(program.act control, .inr output)] (.inr output) finalConfig [charge]
  | more {control configuration reply nextConfig charge trace result finalConfig costs} :
      basis.step input configuration (program.act control) = (.inl reply, nextConfig, charge) →
      Run input (program.upd control reply) nextConfig trace result finalConfig costs →
      Run input control configuration ((program.act control, .inl reply) :: trace) result finalConfig (charge :: costs)

variable {basis program} {input : Display} {control : Control}
  {startConfig middleConfig finalConfig otherFinalConfig : State × Local}
  {trace nextTrace : List (Action × Signal Reply Output)}
  {result : Sum Control (Option Output)} {costs nextCosts : List K}

/-- Join an execution prefix to its continuation and add their bills. -/
theorem inlineBill (cost : CostMonoid K) {resumeControl}
    (prefixRun : Run basis program input control startConfig trace (.inl resumeControl) middleConfig costs)
    (continuation : Run basis program input resumeControl middleConfig nextTrace result finalConfig nextCosts) :
    Run basis program input control startConfig (trace ++ nextTrace) result finalConfig (costs ++ nextCosts) ∧
    cost.fold (costs ++ nextCosts) = cost.add (cost.fold costs) (cost.fold nextCosts) := by
  refine ⟨?_,cost.fold_append ..⟩
  generalize e : Sum.inl resumeControl = a at prefixRun
  induction prefixRun with
  | cut => cases e; exact continuation
  | stop => contradiction
  | more step _ ih => exact .more step (ih continuation e)

/-- With the same starting control, equal length and equal preceding replies determine the same actions. -/
theorem prefixLaw
    {otherDisplay : Display} {otherStartConfig otherEndConfig : State × Local}
    {otherTrace : List (Action × Signal Reply Output)}
    {otherOutcome : Sum Control (Option Output)} {otherCosts : List K}
    (firstRun : Run basis program input control startConfig trace result finalConfig costs)
    (secondRun : Run basis program otherDisplay control otherStartConfig otherTrace otherOutcome otherEndConfig otherCosts)
    (sameLength : trace.length = otherTrace.length)
    (sameReplies : trace.dropLast.map Prod.snd = otherTrace.dropLast.map Prod.snd) :
    trace.map Prod.fst = otherTrace.map Prod.fst := by
  induction firstRun generalizing otherStartConfig otherTrace otherOutcome otherEndConfig otherCosts with
  | cut => cases secondRun <;> simp_all
  | stop => cases secondRun <;> simp_all
  | @more _ _ _ _ _ firstTail _ _ _ _ _ ih =>
    cases secondRun with
    | @more _ _ _ _ _ secondTail => cases firstTail <;> cases secondTail <;> simp_all <;> grind
    | _ => simp_all

/-- Initial pairs are covered by a relation preserving observations, mounts, and primitive behavior. -/
structure Public (basis : Basis K State Local Display Output Action Reply)
    (observe : State → Observation) (initial rel : State → State → Prop) : Prop where
  cover : ∀ {state otherState}, initial state otherState → rel state otherState
  view : ∀ {state otherState}, rel state otherState → observe state = observe otherState
  mount : ∀ {state otherState}, rel state otherState → ∀ input,
    basis.mount state input = basis.mount otherState input
  law : ∀ {state otherState}, rel state otherState → ∀ accessed localState action,
    let first := basis.exec accessed state localState action
    let second := basis.exec accessed otherState localState action
    first.1 = second.1 ∧ rel first.2.1 second.2.1 ∧ first.2.2 = second.2.2

/-- Each run from the first state of an initial pair has a matching run with the same events. -/
theorem publicTrace {observe : State → Observation} {initial rel} {state otherState localState}
    (publicAgreement : Public basis observe initial rel) (initialPair : initial state otherState)
    (run : Run basis program input control (state, localState) trace result finalConfig costs) :
    ∃ otherFinalState otherCosts,
      Run basis program input control (otherState, localState) trace result
        (otherFinalState, finalConfig.2) otherCosts ∧
      rel finalConfig.1 otherFinalState := by
  have related := publicAgreement.cover initialPair
  clear initialPair
  generalize e : (state,localState) = startConfig at run
  induction run generalizing state otherState localState with
  | cut => cases e; exact ⟨_,_,.cut,related⟩
  | @stop w c y r k step =>
    subst c
    have a := publicAgreement.law related (basis.access input (program.act w)) localState (program.act w)
    simp only [Basis.step,Prod.mk.injEq] at step
    dsimp only at a
    rw [step.1,step.2.1] at a
    exact ⟨_,_,.stop (by simp only [Basis.step,← a.1,a.2.2]; rfl),a.2.1⟩
  | @more w c b u k es z r ks step _ ih =>
    subst c
    have a := publicAgreement.law related (basis.access input (program.act w)) localState (program.act w)
    simp only [Basis.step,Prod.mk.injEq] at step
    dsimp only at a
    rw [step.1,step.2.1] at a
    obtain ⟨_,_,g,j⟩ := ih a.2.1 (localState := u.2) rfl
    exact ⟨_,_,.more (by simp only [Basis.step,← a.1,a.2.2]; rfl) g,j⟩

/-- Replacing the meter preserves execution and events while allowing costs to vary. -/
theorem reprice (run : Run basis program input control startConfig trace result finalConfig costs)
    (meter : basis.Input → State → Local → Action → K) :
    ∃ nextCosts,
      Run {basis with meter := meter} program input control startConfig trace result finalConfig nextCosts := by
  induction run with
  | cut => exact ⟨_,.cut⟩
  | stop e =>
    simp only [Basis.step,Prod.mk.injEq] at e
    exact ⟨_,.stop (by simp only [Basis.step,e.1,e.2.1]; rfl)⟩
  | more e _ ih =>
    obtain ⟨_,otherRun⟩ := ih
    simp only [Basis.step,Prod.mk.injEq] at e
    exact ⟨_,.more (by simp only [Basis.step,e.1,e.2.1]; rfl) otherRun⟩

/-- Completed executions from one configuration agree on result, final configuration, and costs. -/
theorem uniqueRun {output otherOutput}
    (run : Run basis program input control startConfig trace (.inr output) finalConfig costs)
    (otherRun : Run basis program input control startConfig nextTrace (.inr otherOutput) otherFinalConfig nextCosts) :
    output = otherOutput ∧ finalConfig = otherFinalConfig ∧ costs = nextCosts := by
  generalize e : Sum.inr output = a at run
  induction run generalizing nextTrace otherFinalConfig nextCosts <;> cases otherRun <;> grind
section
variable {Tag : Type} {tasks : Tag → Task} {ports : ∀ tag, Port (tasks tag)} {Method : Tag → Type}
  (cost : CostMonoid K)
  (basis : ∀ tag, Basis K State Local (ports tag).Display (ports tag).Submission Action Reply)
  {ControlOf : ∀ tag, Method tag → Type} (code : ∀ tag method, Program (ControlOf tag method) Action Reply)
  (use : State → (tag : Tag) → Method tag → Prop)

/-- A submitted output, resulting state, and folded bill witnessed by a complete run. -/
def Returns (state : State) (tag : Tag) (method : Method tag)
    (input : (ports tag).Display) (submission : (ports tag).Submission × State × K) :=
  ∃ trace costs finalLocal,
    Run (basis tag) (code tag method) input (code tag method).entry (state, (basis tag).mount state input)
      trace (.inr (some submission.1)) (submission.2.1, finalLocal) costs ∧
    submission.2.2 = cost.fold costs

open Classical in
/-- Return the output, final state, and bill of a successful mounted execution if one exists. -/
noncomputable def toInterpreter : Interpreter K ports State Method :=
  ⟨use, fun state tag method input =>
    if run : ∃ submission, Returns cost basis code state tag method input submission
    then some run.choose else none⟩

/-- Interpreter submissions are exactly the successful mounted runs and their folded bills. -/
theorem exact_run {state tag method input output finalState bill} :
    (toInterpreter cost basis code use).run state tag method input = some (output,finalState,bill) ↔
    ∃ trace costs finalLocal,
      Run (basis tag) (code tag method) input (code tag method).entry (state, (basis tag).mount state input)
        trace (.inr (some output)) (finalState, finalLocal) costs ∧ bill = cost.fold costs := by
  change _ ↔ Returns cost basis code state tag method input (output,finalState,bill)
  simp only [toInterpreter]
  split
  · next run =>
    constructor
    · intro e
      exact Option.some.inj e ▸ run.choose_spec
    · rintro ⟨_,_,_,first,second⟩
      obtain ⟨_,_,_,c,d⟩ := run.choose_spec
      have := uniqueRun first c
      grind
  · grind

/-- Transport a submission along the initial relation while preserving the final-state relation. -/
theorem transport {observe : State → Observation} {initial rel} {state otherState tag method input output finalState bill}
    (publicAgreement : Public (basis tag) observe initial rel) (initialPair : initial state otherState)
    (run : (toInterpreter cost basis code use).run state tag method input = some (output,finalState,bill)) :
    ∃ otherFinalState otherBill,
      (toInterpreter cost basis code use).run otherState tag method input = some (output, otherFinalState, otherBill) ∧
      rel finalState otherFinalState := by
  obtain ⟨_,_,_,matchedRun,_⟩ := (exact_run ..).mp run
  obtain ⟨otherFinalState,otherCosts,matchingRun,first⟩ := publicTrace publicAgreement initialPair matchedRun
  rw [publicAgreement.mount (publicAgreement.cover initialPair)] at matchingRun
  exact ⟨otherFinalState,_,(exact_run ..).mpr ⟨_,_,_,matchingRun,rfl⟩,first⟩

/-- The two states of an initial pair admit exactly the same submitted outputs. -/
theorem publicRun {observe : State → Observation} {initial rel} {state otherState tag}
    (method : Method tag) (input : (ports tag).Display) (output : (ports tag).Submission)
    (publicAgreement : Public (basis tag) observe initial rel) (initialPair : initial state otherState) :
    (∃ finalState bill, (toInterpreter cost basis code use).run state tag method input = some (output,finalState,bill)) ↔
    (∃ otherFinalState otherBill,
      (toInterpreter cost basis code use).run otherState tag method input = some (output, otherFinalState, otherBill)) := by
  have reversed : Public (basis tag) observe
      (fun first second => initial second first) (fun first second => rel second first) :=
    { cover := fun related => publicAgreement.cover related
      view := fun related => (publicAgreement.view related).symm
      mount := fun related display => (publicAgreement.mount related display).symm
      law := fun related accessed localState action =>
        let matched := publicAgreement.law related accessed localState action
        ⟨matched.1.symm, matched.2.1, matched.2.2.symm⟩ }
  constructor
  · rintro ⟨_,_,run⟩
    obtain ⟨_,_,matchedRun,_⟩ := transport cost basis code use publicAgreement initialPair run
    exact ⟨_,_,matchedRun⟩
  · rintro ⟨_,_,run⟩
    obtain ⟨_,_,matchedRun,_⟩ := transport cost basis code use reversed initialPair run
    exact ⟨_,_,matchedRun⟩

/-- Recover the output at an actual bill from a matching execution on the other state. -/
theorem fixedBill {observe : State → Observation} {initial rel} {state otherState tag method input output finalState bill}
    (publicAgreement : Public (basis tag) observe initial rel) (initialPair : initial state otherState)
    (actual : ∃ otherOutput,
      (toInterpreter cost basis code use).run state tag method input = some (otherOutput, finalState, bill)) :
    (toInterpreter cost basis code use).run state tag method input = some (output,finalState,bill) ↔
    ∃ otherFinalState otherBill,
      (toInterpreter cost basis code use).run otherState tag method input = some (output, otherFinalState, otherBill) ∧
      rel finalState otherFinalState := by
  refine ⟨transport cost basis code use publicAgreement initialPair,?_⟩
  rintro ⟨otherFinalState,otherBill,matchedRun,_⟩
  obtain ⟨otherOutput,run⟩ := actual
  obtain ⟨_,_,matchingRun,_⟩ := transport cost basis code use publicAgreement initialPair run
  rw [matchedRun] at matchingRun
  cases matchingRun
  exact run
end

/-- Witness a marking of the costs as paid or silent, indexed by the number of paid steps
and the leading silent gap. Silent steps have nonnegative work and stay within the allowance. -/
inductive Paid (workOf : K → Rat) (floor : Rat) (allowance : Nat) : Nat → Nat → List K → Prop
  | nil : Paid workOf floor allowance 0 0 []
  | silent {gap count costs charge} : gap < allowance → 0 ≤ workOf charge →
      Paid workOf floor allowance gap count costs →
      Paid workOf floor allowance (gap + 1) count (charge :: costs)
  | pay {gap count costs charge} : floor ≤ workOf charge →
      Paid workOf floor allowance gap count costs →
      Paid workOf floor allowance 0 (count + 1) (charge :: costs)

/-- A discount of at most one preserves a residual work floor. -/
theorem discounted (workOf : K → Rat) {floor : Rat} {charge : K}
    (residual direct credit : Rat) (direct_nonnegative : 0 ≤ direct) (cap : credit ≤ 1)
    (floor_le : floor ≤ residual) (law : workOf charge = residual + (1 - credit) * direct) :
    floor ≤ workOf charge := by
  have := Rat.mul_nonneg (show 0 ≤ 1 - credit by grind) direct_nonnegative
  grind

/-- The bill covers the floor times the paid count, giving a growing work bound for a positive floor.
The paid count and silent allowance also bound the trace length. -/
theorem residual (cost : CostMonoid K) (workOf : K → Rat)
    (work_zero : workOf cost.zero = 0)
    (work_add : ∀ first second, workOf (cost.add first second) = workOf first + workOf second)
    {floor : Rat} {allowance gap count : Nat} {costs : List K}
    (paid : Paid workOf floor allowance gap count costs) :
    floor * count ≤ workOf (cost.fold costs) ∧ gap ≤ allowance ∧
      costs.length ≤ count + allowance * count + gap := by
  induction paid with
  | nil => simp [CostMonoid.fold, work_zero]
  | @silent gap count costs charge _ nonnegative _ inductionHypothesis =>
    refine ⟨?_, by omega, by rw [List.length_cons]; omega⟩
    change _ ≤ workOf (cost.add charge (cost.fold costs))
    rw [work_add]
    grind
  | @pay gap count costs charge chargeFloor _ inductionHypothesis =>
    refine ⟨?_, Nat.zero_le _, by rw [Nat.mul_succ, List.length_cons]; omega⟩
    change _ ≤ workOf (cost.add charge (cost.fold costs))
    rw [work_add, Rat.natCast_add, Rat.mul_add]
    grind

end Computation
