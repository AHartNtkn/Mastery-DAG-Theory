import FourCost
import Computation

open Order Comparison Contracts

namespace Computation
open FourCost

/-- Expose the same public observation in either hidden state. -/
def hiddenView (_ : Bool) := ()

/-- Relate either hidden state to either other state. -/
def related (_ _ : Bool) := True
namespace Latch

/-- Submit true on the only input. -/
def task : Task := ⟨Unit,Bool,inferInstance,fun _ b => b = true,fun _ => ⟨_,rfl⟩⟩

/-- Present and read the latch task directly. -/
def port (_ : Unit) : Port task := ⟨Unit,Bool,id,id⟩

/-- Toggle the hidden bit before submitting true, with a state-dependent charge. -/
def latch (_ : Unit) : Basis FourCost Bool Unit Unit Bool Bool Bool :=
  ⟨Unit,fun _ _ => (),fun _ _ => (),fun _ s _ a =>
    if a then (.inr (some true),s,()) else (.inl true,!s,()),
    fun _ s _ a => cell (if a || s then 1 else 2) 1⟩

/-- Perform the action selected by the current control bit and use the reply as the next bit. -/
def code (_ _ : Unit) : Program Bool Bool Bool := ⟨false,id,fun _ b => b⟩

/-- Allow the latch program in either hidden state. -/
def use (_ : Bool) (_ _ : Unit) := True

/-- Interpret the latch program with the concrete cost monoid. -/
noncomputable def judge := toInterpreter FourCost.costMonoid (ports := port) (Method := fun _ => Unit)
  (ControlOf := fun _ _ => Bool) latch code use

/-- The latch meets the public agreement contract across all hidden states. -/
theorem privacy : Public (latch ()) hiddenView related related :=
  ⟨fun h => h,fun _ => rfl,fun _ _ => rfl,fun _ _ _ a => by cases a <;> exact ⟨rfl,trivial,rfl⟩⟩

/-- The same observable latch trace can have distinct final states and bills. -/
theorem hidden :
    ∃ trace firstCosts secondCosts firstState secondState, Run (latch ()) (code () ()) () false (false,()) trace (.inr (some true)) (firstState,()) firstCosts ∧
      Run (latch ()) (code () ()) () false (true,()) trace (.inr (some true)) (secondState,()) secondCosts ∧
      judge.run false () () () = some (true,firstState,FourCost.costMonoid.fold firstCosts) ∧
      judge.run true () () () = some (true,secondState,FourCost.costMonoid.fold secondCosts) ∧ firstState ≠ secondState ∧ FourCost.costMonoid.fold firstCosts ≠ FourCost.costMonoid.fold secondCosts := by
  have h : Run (latch ()) (code () ()) () false (false,())
      [(false,.inl true),(true,.inr (some true))] (.inr (some true)) (true,()) [cell 2 1,cell 1 1] :=
    .more rfl (.stop rfl)
  have g : Run (latch ()) (code () ()) () false (true,())
      [(false,.inl true),(true,.inr (some true))] (.inr (some true)) (false,()) [cell 1 1,cell 1 1] :=
    .more rfl (.stop rfl)
  have a : judge.run false () () () = some (true,true,FourCost.costMonoid.fold [cell 2 1,cell 1 1]) :=
    (exact_run ..).mpr ⟨_,_,_,h,rfl⟩
  obtain ⟨secondState,k,b⟩ := (publicRun FourCost.costMonoid (ports := port) (Method := fun _ => Unit) (ControlOf := fun _ _ => Bool)
    latch code use () () true privacy (show related false true from trivial)).mp ⟨_,_,a⟩
  obtain ⟨_,_,_,j,e⟩ := (exact_run ..).mp b
  obtain ⟨_,rv,ke⟩ := uniqueRun j g
  have : secondState = false := congrArg Prod.fst rv
  subst secondState
  rw [e,ke] at b
  refine ⟨_,_,_,_,_,h,g,a,b,by decide,?_⟩
  intro eq
  exact absurd (congrArg (fun c => c.work.val) eq) (by decide +kernel)
end Latch

namespace Unary

/-- The program phases for testing, routing, copying, and finishing. -/
inductive Phase where
  | test | turn (more last : Bool) | push | finish
open Phase

/-- Local storage for the current tape, saved tape, and number of copied marks. -/
abbrev Config := Nat × Option Nat × Nat

/-- Two lengths represented by unary tapes. -/
abbrev Input := Nat × Nat

/-- Submit the sum of the two tape lengths. -/
def task : Task := ⟨Input,Nat,inferInstance,fun input output => output = input.1+input.2,fun _ => ⟨_,rfl⟩⟩

/-- Display the two lengths and read a submitted length directly. -/
def port (_ : Unit) : Port task := ⟨Input,Nat,id,id⟩

/-- Grant the trained state one unit of discount credit. -/
def credit (trained : Bool) := if trained then 1 else 0

/-- Apply the credit to a copy action with direct work one. -/
def price (trained : Bool) := 0 + (1-credit trained)*1

/-- Copy both unary tapes one mark at a time, metering the evolving local storage. -/
def copier (_ : Unit) : Basis FourCost Bool Config Input Nat Phase Phase :=
  ⟨Unit,fun _ (first,second) => (first,some second,0),fun _ _ => (),fun _ trained (remaining,saved,copied) phase =>
    match phase with
    | test => match remaining with
      | 0 => (.inl (turn false saved.isNone),trained,saved.getD 0,none,copied)
      | remaining + 1 => (.inl (turn true false),trained,remaining,saved,copied)
    | turn more last => (.inl (if more then push else if last then finish else test),trained,remaining,saved,copied)
    | push => (.inl test,trained,remaining,saved,copied+1)
    | finish => (.inr (some copied),trained,0,none,0),
    fun _ trained configuration a => cell (match a with | push => price trained | _ => 1) (configuration.2.2+1)⟩

/-- Follow the phase returned by the copier, starting with a tape test. -/
def code (_ _ : Unit) : Program Phase Phase Phase := ⟨test,id,fun _ b => b⟩

/-- Allow the unary program in either training state. -/
def use (_ : Bool) (_ _ : Unit) := True

/-- Interpret the copier with the concrete cost monoid. -/
noncomputable def judge := toInterpreter FourCost.costMonoid (ports := port) (Method := fun _ => Unit)
  (ControlOf := fun _ _ => Phase) copier code use

/-- Training neither changes the visible state nor changes how the tapes are processed. -/
theorem privacy : Public (copier ()) hiddenView related related := by
  refine ⟨fun h => h,fun _ => rfl,fun _ _ => rfl,?_⟩
  rintro trained otherTrained _ _ ⟨remaining,saved,copied⟩ phase
  cases phase <;> cases remaining <;> exact ⟨rfl,trivial,rfl⟩

/-- An allowed discount leaves each copy action with nonnegative work. -/
theorem pushLaw (trained : Bool) (copied : Nat) : 0 ≤ (cell (price trained) (copied+1)).work.val :=
  discounted workOf 0 1 (credit trained) (by decide) (by cases trained <;> decide +kernel)
    Rat.le_refl (by change ((price trained : Nat) : Rat) = _; cases trained <;> decide +kernel)

/-- A completed phase run with its exact work, memory, and number of paid steps. -/
def Done (trained : Bool) (input : Input) (phase : Phase) (configuration : Config) (output work memory paidSteps : Nat) :=
  ∃ trace costs, Run (copier ()) (code () ()) input phase (trained,configuration) trace (.inr (some output)) (trained,0,none,0) costs ∧
    FourCost.costMonoid.fold costs = cell work memory ∧ Paid workOf 1 1 0 paidSteps costs

/-- Prepending one tape to an execution adds its precise work and number of paid steps. -/
theorem tape {trained : Bool} {input : Input} {copied output work memory paidSteps : Nat} (remaining : Nat) (saved : Option Nat) (fits : copied+remaining+1 ≤ memory)
    (tail : Done trained input (if saved.isNone then finish else test) (saved.getD 0,none,copied+remaining) output work memory paidSteps) :
    Done trained input test (remaining,saved,copied) output ((2+price trained)*remaining+2+work) memory (2*remaining+2+paidSteps) := by
  induction remaining generalizing copied with
  | zero =>
    obtain ⟨_,_,h,e,g⟩ := tail
    refine ⟨_,_,.more rfl (.more rfl h),?_,?_⟩
    · simp only [CostMonoid.fold, FourCost.costMonoid, List.foldr_cons] at e ⊢
      dsimp [copier,code]
      rw [e,cell_add fits,cell_add fits]
      congr 1 <;> omega
    · rw [show 2*0+2+paidSteps = paidSteps+1+1 by omega]
      exact .pay Rat.le_refl (.pay Rat.le_refl g)
  | succ remaining ih =>
    rw [show copied+(remaining+1) = copied+1+remaining by omega] at tail
    obtain ⟨_,_,h,e,g⟩ := ih (copied := copied+1) (by omega) tail
    refine ⟨_,_,.more rfl (.more rfl (.more rfl h)),?_,?_⟩
    · simp only [CostMonoid.fold, FourCost.costMonoid, List.foldr_cons] at e ⊢
      dsimp [copier,code]
      have le : copied+1 ≤ memory := by omega
      rw [e,cell_add le,cell_add le,cell_add le,Nat.mul_succ]
      congr 1 <;> omega
    · rw [show 2*(remaining+1)+2+paidSteps = 2*remaining+2+paidSteps+1+1 by omega]
      exact .pay Rat.le_refl (.pay Rat.le_refl (.silent (by decide) (pushLaw trained copied) g))

/-- The complete copier returns the sum and has an exact bill and paid-step count. -/
theorem addition (trained : Bool) (first second : Nat) :
    Done trained (first,second) test (first,some second,0) (first+second) ((2+price trained)*(first+second)+5) (first+second+1) (2*(first+second)+5) := by
  have last : Done trained (first,second) finish (0,none,first+second) (first+second) 1 (first+second+1) 1 :=
    ⟨_,_,.stop rfl,by exact FourCost.add_zero _,.pay Rat.le_refl .nil⟩
  have secondTape := tape second none (by omega) last
  rw [← Nat.zero_add first] at secondTape
  have bothTapes := tape first (some second) (by omega) secondTape
  rw [Nat.mul_add,Nat.mul_add 2 first second]
  simp only [Nat.zero_add] at bothTapes
  grind

/-- The copier bill as a function of training and both tape lengths. -/
def bill (trained : Bool) (first second : Nat) := cell ((2+price trained)*(first+second)+5) (first+second+1)

/-- The interpreter returns the sum, the original state, and the exact copier bill. -/
theorem result (trained : Bool) (first second : Nat) :
    judge.run trained () () (first,second) = some (first+second,trained,bill trained first second) := by
  obtain ⟨_,_,h,e,_⟩ := addition trained first second
  exact (exact_run ..).mpr ⟨_,_,_,h,e.symm⟩

/-- The copier solves every unary addition input in either training state. -/
theorem total (trained : Bool) : TotalAt judge trained () () :=
  ⟨trivial,fun (first,second) => ⟨_,_,_,result trained first second,rfl⟩⟩

/-- Trained and untrained runs have the same trace but different work formulas. -/
theorem shared (first second : Nat) :
    ∃ trace costs nextCosts, Run (copier ()) (code () ()) (first,second) test (false,first,some second,0)
        trace (.inr (some (first+second))) (false,0,none,0) costs ∧
      Run (copier ()) (code () ()) (first,second) test (true,first,some second,0)
        trace (.inr (some (first+second))) (true,0,none,0) nextCosts ∧
      FourCost.costMonoid.fold costs = cell (3*(first+second)+5) (first+second+1) ∧
      FourCost.costMonoid.fold nextCosts = cell (2*(first+second)+5) (first+second+1) := by
  obtain ⟨_,_,h,e,_⟩ := addition false first second
  obtain ⟨_,_,g,eq,_⟩ := addition true first second
  obtain ⟨otherTrained,nextCosts,j,_⟩ := publicTrace privacy (show related false true from trivial) h
  obtain ⟨_,sameConfig,sameCosts⟩ := uniqueRun j g
  have trainedEq : otherTrained = true := congrArg Prod.fst sameConfig
  subst otherTrained
  exact ⟨_,_,_,h,j,e,sameCosts ▸ eq⟩

/-- The trained run meets the residual work lower bound and the exact memory bill. -/
theorem automatic (first second : Nat) :
    ∃ charge, judge.run true () () (first,second) = some (first+second,true,charge) ∧
      ((2*(first+second)+5 : Nat) : Rat) ≤ charge.work.val ∧ charge.mem = nq (first+second+1) := by
  obtain ⟨_,_,h,e,g⟩ := addition true first second
  refine ⟨_,(exact_run ..).mpr ⟨_,_,_,h,rfl⟩,?_,by rw [e]; rfl⟩
  simpa only [Rat.one_mul, workOf] using (residual FourCost.costMonoid workOf workOf_zero workOf_add g).1

/-- An isolated tape has the displayed work, memory, and paid-step count. -/
theorem isolated (first : Nat) : Done false (first,0) test (first,none,0) first (3*first+2+1) (first+1) (2*first+2+1) := by
  have last : Done false (first,0) finish (0,none,0+first) first 1 (first+1) 1 := by
    rw [Nat.zero_add]
    exact ⟨_,_,.stop rfl,FourCost.add_zero _,.pay Rat.le_refl .nil⟩
  exact tape (copied := 0) first none (by omega) last

/-- A two-tape run uses more memory than the maximum of the two isolated runs. -/
theorem context :
    Done false (2,0) test (2,none,0) 2 9 3 7 ∧
    Done false (3,0) test (3,none,0) 3 12 4 9 ∧
    judge.run false () () (2,3) = some ((5 : Nat),false,cell 20 6) ∧ 6 > max 3 4 :=
  ⟨isolated 2,isolated 3,result false 2 3,by decide⟩

/-- After copying the first tape, the second becomes the current tape. -/
theorem firstCopy (trained : Bool) (input : Input) (first second copied : Nat) :
    ∃ trace costs, Run (copier ()) (code () ()) input test (trained,first,some second,copied)
      trace (.inl test) (trained,second,none,copied+first) costs := by
  induction first generalizing copied with
  | zero => exact ⟨_,_,.more rfl (.more rfl .cut)⟩
  | succ first ih =>
    rw [show copied+(first+1) = copied+1+first by omega]
    obtain ⟨_,_,h⟩ := ih (copied+1)
    exact ⟨_,_,.more rfl (.more rfl (.more rfl h))⟩

/-- Joining the first-copy prefix and the second-copy suffix gives the complete run and bill. -/
theorem wrapper (trained : Bool) (first second : Nat) :
    ∃ trace continuation costs nextCosts,
      Run (copier ()) (code () ()) (first,second) test (trained,first,some second,0) trace (.inl test) (trained,second,none,first) costs ∧
      Run (copier ()) (code () ()) (first,second) test (trained,second,none,first) continuation (.inr (some (first+second))) (trained,0,none,0) nextCosts ∧
      Run (copier ()) (code () ()) (first,second) test (trained,first,some second,0) (trace ++ continuation)
        (.inr (some (first+second))) (trained,0,none,0) (costs ++ nextCosts) ∧
      judge.run trained () () (first,second) = some (first+second,trained,(FourCost.costMonoid.fold costs).add (FourCost.costMonoid.fold nextCosts)) := by
  obtain ⟨_,_,h⟩ := firstCopy trained (first,second) first second 0
  rw [Nat.zero_add] at h
  have last : Done trained (first,second) finish (0,none,first+second) (first+second) 1 (first+second+1) 1 :=
    ⟨_,_,.stop rfl,FourCost.add_zero _,.pay Rat.le_refl .nil⟩
  obtain ⟨_,_,g,_,_⟩ := tape second none (by omega) last
  obtain ⟨j,e⟩ := inlineBill FourCost.costMonoid h g
  exact ⟨_,_,_,_,h,g,j,(exact_run ..).mpr ⟨_,_,_,j,e.symm⟩⟩
end Unary
namespace Lamps

/-- The switch bit followed by the left and right lamp bits. -/
abbrev Panel := Bool × Bool × Bool

/-- A position that may be sampled on the panel. -/
inductive Field where | switch | left | right deriving DecidableEq
open Field

/-- Read the selected switch or lamp from the panel. -/
def readBit (panel : Panel) : Field → Bool
  | switch => panel.1 | left => panel.2.1 | right => panel.2.2

/-- Request a fixed lamp or let the switch select the lamp. -/
inductive Tag where | prompt (target : Bool) | mixed
open Tag

/-- Return the requested lamp bit according to the task and panel. -/
def goal (tag : Tag) (panel : Panel) := if (match tag with
  | prompt target => target | mixed => panel.1) then panel.2.2 else panel.2.1

/-- Check a submission against the lamp selected by the assessment. -/
def task (tag : Tag) : Task := ⟨Panel,Bool,inferInstance,fun panel b => b = goal tag panel,fun _ => ⟨_,rfl⟩⟩

/-- Display the panel and read the submitted bit directly. -/
def port (tag : Tag) : Port (task tag) := ⟨Panel,Bool,id,id⟩

/-- A decision tree that branches on a panel field or emits a Boolean output. -/
inductive Tree where
  | emit (bit : Bool)
  | ask (field : Field) (yes no : Tree)
open Tree

/-- Sample one field or submit a Boolean value. -/
inductive Action where
  | sample (field : Field)
  | write (bit : Bool)
open Action

/-- Expose the sampled bit to the action and a constant to submissions. -/
def access (panel : Panel) : Action → Bool
  | sample field => readBit panel field
  | write _ => false

/-- Price each action according to the training state and sampled bit. -/
def fee (trainedState bit : Bool) : Action → Nat
  | sample switch => if trainedState && bit then 4 else 2
  | sample _ => if trainedState then 2 else 3
  | write _ => 1

/-- Interpret tree actions using the shared sampling semantics and state-dependent meter. -/
def basis (_ : Tag) : Basis FourCost Bool Unit Panel Bool Action Bool :=
  ⟨Bool,fun _ _ => (),access,fun bit trainedState _ a => match a with
    | sample _ => (.inl bit,trainedState,())
    | write b => (.inr (some b),trainedState,()),
    fun bit trainedState _ a => cell (fee trainedState bit a) 1⟩

/-- Compile a decision tree into its action and reply-dependent controller. -/
def code (_ : Tag) (tree : Tree) : Program Tree Action Bool :=
  ⟨tree,fun control => match control with
    | emit bit => write bit
    | ask field _ _ => sample field,
    fun control reply => match control with
    | emit bit => emit bit
    | ask _ yesBranch noBranch => if reply then yesBranch else noBranch⟩

/-- Allow every decision tree in either training state. -/
def use (_ : Bool) (_ : Tag) (_ : Tree) := True

/-- Interpret the lamp decision trees with the concrete cost monoid. -/
noncomputable def judge := toInterpreter FourCost.costMonoid (ports := port) (Method := fun _ => Tree)
  (ControlOf := fun _ _ => Tree) basis code use

/-- Training changes costs while preserving public observations, mounts, and answers. -/
theorem privacy (tag) : Public (basis tag) hiddenView related related :=
  ⟨fun h => h,fun _ => rfl,fun _ _ => rfl,fun _ _ _ a => by cases a <;> exact ⟨rfl,trivial,rfl⟩⟩

/-- A sampled or submitted action and its resulting signal. -/
abbrev Event := Action × Signal Bool Bool
variable {trainedState finalState : Bool} {tag : Tag} {tree control : Tree} {panel otherPanel : Panel} {answer : Bool}
  {trace : List Event} {finalConfig : Bool × Unit}

/-- A tree is total exactly when it has a correct completed run for each panel. -/
theorem correct : TotalAt judge trainedState tag tree ↔ ∀ panel : Panel, ∃ trace costs finalConfig,
    Run (basis tag) (code tag tree) panel tree (trainedState,()) trace (.inr (some (goal tag panel))) finalConfig costs := by
  constructor
  · intro h panel
    obtain ⟨answer,finalState,k,g,e⟩ := h.2 panel
    change answer = goal tag panel at e
    subst answer
    obtain ⟨_,_,_,j,_⟩ := (exact_run ..).mp g
    exact ⟨_,_,_,j⟩
  · intro h
    refine ⟨trivial,fun panel => ?_⟩
    obtain ⟨_,_,⟨finalState,l⟩,g⟩ := h panel
    exact ⟨goal tag panel,finalState,_,(exact_run ..).mpr ⟨_,_,_,g,rfl⟩,rfl⟩

/-- A tree that is total in one training state remains total in the other. -/
theorem transfer (total : TotalAt judge trainedState tag tree) (otherTrainedState : Bool) : TotalAt judge otherTrainedState tag tree := by
  refine ⟨trivial,fun panel => ?_⟩
  obtain ⟨answer,_,_,g,e⟩ := total.2 panel
  obtain ⟨_,_,j⟩ := (publicRun FourCost.costMonoid (ports := port) (Method := fun _ => Tree) (ControlOf := fun _ _ => Tree)
    basis code use tree (tag := tag) (port tag |>.display panel) answer (privacy tag)
    (show related trainedState otherTrainedState from trivial)).mp ⟨_,_,g⟩
  exact ⟨_,_,_,j,e⟩

/-- Detect whether a trace examines any field on which two panels differ. -/
def hit (panel otherPanel : Panel) (trace : List Event) :=
  trace.any fun e => access panel e.1 != access otherPanel e.1

/-- A trace can be replayed on any panel agreeing on its accessed fields. -/
theorem replay {result} {config : Bool × Unit}
    (run : Run (basis tag) (code tag tree) panel control config trace result finalConfig costs) (miss : hit panel otherPanel trace = false) :
    Run (basis tag) (code tag tree) otherPanel control config trace result finalConfig costs := by
  induction run with
  | cut => exact .cut
  | stop step =>
    simp [hit] at miss
    rw [localAccess (basis tag) (input := panel) (otherInput := otherPanel) _ _ miss] at step
    exact .stop step
  | more step _ ih =>
    simp only [hit,List.any_cons,Bool.or_eq_false_iff, bne_eq_false_iff_eq] at miss
    rw [localAccess (basis tag) (input := panel) (otherInput := otherPanel) _ _ miss.1] at step
    exact .more step (ih miss.2)

/-- A correct trace must distinguish panels requiring different outputs. -/
theorem needs (all : TotalAt judge trainedState tag tree)
    (run : Run (basis tag) (code tag tree) panel tree (trainedState,()) trace (.inr (some answer)) finalConfig costs)
    (diffGoal : goal tag panel ≠ goal tag otherPanel) : hit panel otherPanel trace = true := by
  obtain ⟨_,_,_,g⟩ := correct.mp all panel
  obtain ⟨_,_,_,j⟩ := correct.mp all otherPanel
  cases e : hit panel otherPanel trace with
  | true => rfl
  | false =>
    have a := replay run e
    exact False.elim (diffGoal (Option.some.inj ((uniqueRun g run).1.trans (uniqueRun a j).1)))

/-- Charge the stated amount if an action accesses a distinguishing field. -/
def weight (panel otherPanel : Panel) (tariff : Nat) (action : Action) :=
  if access panel action != access otherPanel action then tariff else 0

/-- Charge the stated amount once if the trace examines a distinguishing field. -/
def due (panel otherPanel : Panel) (tariff : Nat) (trace : List Event) := if hit panel otherPanel trace then tariff else 0

/-- The charge due on a trace is bounded by its first action and remaining trace. -/
theorem charge (panel otherPanel : Panel) (tariff : Nat) (event : Event) (trace : List Event) :
    due panel otherPanel tariff (event::trace) ≤ weight panel otherPanel tariff event.1 + due panel otherPanel tariff trace := by
  simp only [weight,due,hit,List.any_cons]
  grind

/-- Any submission pays for emitting and for the distinguishing fields it checks. -/
theorem bound {firstAlternative secondAlternative : Panel} {firstWeight secondWeight : Nat} {localState : Unit}
    (run : Run (basis tag) (code tag tree) panel control (trainedState,localState) trace (.inr (some answer)) finalConfig costs)
    (tariff : ∀ field,
      weight panel firstAlternative firstWeight (sample field) + weight panel secondAlternative secondWeight (sample field) ≤
      fee trainedState (readBit panel field) (sample field)) :
    ((1 + due panel firstAlternative firstWeight trace + due panel secondAlternative secondWeight trace : Nat) : Rat) ≤ (FourCost.costMonoid.fold costs).work.val := by
  generalize e : Sum.inr (some answer) = result at run
  generalize d : (trainedState,localState) = c at run
  induction run generalizing localState with
  | cut => contradiction
  | @stop w c o endConfig k step =>
    subst c
    cases w with
    | ask => simp [Basis.step,basis,code] at step
    | emit bit =>
      have hk := (congrArg (fun result => result.2.2) step)
      change cell 1 1 = k at hk
      subst k
      rw [show FourCost.costMonoid.fold [cell 1 1] = cell 1 1 from FourCost.add_zero _]
      exact Rat.le_refl
  | @more w c bit nextConfig k trace result endConfig costs step _ ih =>
    subst c
    cases w with
    | emit => simp [Basis.step,basis,code] at step
    | ask field yes no =>
      change (Sum.inl (readBit panel field),(trainedState,()),cell (fee trainedState (readBit panel field) (sample field)) 1) =
        (Sum.inl bit,nextConfig,k) at step
      simp only [Prod.mk.injEq] at step
      obtain ⟨_,rfl,rfl⟩ := step
      have tail := ih e (localState := ()) rfl
      let ev : Event := (sample field,.inl bit)
      have ca := charge panel firstAlternative firstWeight ev trace
      have cb := charge panel secondAlternative secondWeight ev trace
      have cost : weight panel firstAlternative firstWeight ev.1 + weight panel secondAlternative secondWeight ev.1 ≤
          fee trainedState (readBit panel field) (sample field) := tariff field
      have le : 1 + due panel firstAlternative firstWeight (ev::trace) + due panel secondAlternative secondWeight (ev::trace) ≤
          fee trainedState (readBit panel field) (sample field) +
            (1 + due panel firstAlternative firstWeight trace + due panel secondAlternative secondWeight trace) := by omega
      apply Rat.le_trans (Rat.natCast_le_natCast.mpr le)
      rw [Rat.natCast_add]
      exact (Rat.add_le_add_left).mpr tail

/-- Every total tree pays the stated work floor for a prompt or conflicting lamps. -/
theorem lower (all : TotalAt judge trainedState tag tree) (switchBit leftLamp rightLamp : Bool) {charge}
    (run : judge.run trainedState tag tree (switchBit,leftLamp,rightLamp) = some (answer,finalState,charge)) :
    3 ≤ charge.work.val ∧ (tag = mixed → leftLamp ≠ rightLamp → (if trainedState && switchBit then 7 else if trainedState then 5 else 6) ≤ charge.work.val) := by
  obtain ⟨trace,costs,l,h,rfl⟩ := (exact_run ..).mp run
  have lamps := needs (panel := (switchBit,leftLamp,rightLamp)) (otherPanel := (switchBit,!leftLamp,!rightLamp)) all h
    (by cases tag <;> simp [goal] <;> split <;> simp)
  constructor
  · have j := bound (firstAlternative := (switchBit,!leftLamp,!rightLamp)) (secondAlternative := (switchBit,leftLamp,rightLamp)) (firstWeight := 2) (secondWeight := 0) h
      (by intro g; cases g <;> cases trainedState <;> cases switchBit <;> cases leftLamp <;> cases rightLamp <;> decide)
    simp only [due,lamps,ite_true,ite_self] at j
    exact j
  intro ht ne
  subst tag
  have sw := needs (panel := (switchBit,leftLamp,rightLamp)) (otherPanel := (!switchBit,leftLamp,rightLamp)) all h
    (by cases switchBit <;> simp [goal,ne,Ne.symm ne])
  have j := bound (firstAlternative := (switchBit,!leftLamp,!rightLamp)) (secondAlternative := (!switchBit,leftLamp,rightLamp))
    (firstWeight := if trainedState then 2 else 3) (secondWeight := if trainedState && switchBit then 4 else 2) h
    (by intro g; cases g <;> cases trainedState <;> cases switchBit <;> cases leftLamp <;> cases rightLamp <;> decide)
  simp only [due,lamps,sw,ite_true] at j
  cases trainedState <;> cases switchBit <;> exact j

/-- Sample the requested lamp and emit the observed bit. -/
def lamp (chooseRight : Bool) := ask (if chooseRight then right else left) (emit true) (emit false)

/-- Read the chosen lamp directly, sampling the switch first when necessary. -/
def policy : Tag → Tree
  | prompt target => lamp target
  | mixed => ask switch (lamp true) (lamp false)

/-- The policy work for each state, assessment, and switch setting. -/
def work (trainedState : Bool) (tag : Tag) (switchBit : Bool) : Nat :=
  match tag with
  | prompt _ => if trainedState then 3 else 4
  | mixed => if trainedState then if switchBit then 7 else 5 else 6

/-- The same policy has the stated state-dependent work on each panel. -/
theorem interference (trainedState : Bool) (tag : Tag) (switchBit leftLamp rightLamp : Bool) :
    judge.run trainedState tag (policy tag) (switchBit,leftLamp,rightLamp) = some (goal tag (switchBit,leftLamp,rightLamp),trainedState,cell (work trainedState tag switchBit) 1) := by
  apply (exact_run ..).mpr
  cases tag with
  | prompt target =>
    cases target <;> cases leftLamp <;> cases rightLamp <;>
      refine ⟨_,_,_,.more rfl (.stop rfl),?_⟩ <;>
      dsimp [basis,code,policy,lamp,access,readBit,fee,CostMonoid.fold,FourCost.costMonoid] <;>
      rw [FourCost.add_zero,cell_add (Nat.le_refl 1)] <;> cases trainedState <;> rfl
  | mixed =>
    cases switchBit <;> cases leftLamp <;> cases rightLamp <;>
      refine ⟨_,_,_,.more rfl (.more rfl (.stop rfl)),?_⟩ <;>
      dsimp [basis,code,policy,lamp,access,readBit,fee,CostMonoid.fold,FourCost.costMonoid] <;>
      rw [FourCost.add_zero,cell_add (Nat.le_refl 1),cell_add (Nat.le_refl 1)] <;> cases trainedState <;> rfl

/-- The prescribed policy solves every panel in either training state. -/
theorem solves (trainedState tag) : TotalAt judge trainedState tag (policy tag) := by
  refine ⟨trivial,?_⟩
  rintro ⟨switchBit,leftLamp,rightLamp⟩
  exact ⟨_,_,_,interference trainedState tag switchBit leftLamp rightLamp,rfl⟩

/-- A mixed assessment cannot be solved by ignoring the switch. -/
theorem collapsed : ¬ ∃ g : Bool × Bool → Bool, ∀ switchBit leftLamp rightLamp, g (leftLamp,rightLamp) = goal mixed (switchBit,leftLamp,rightLamp) := by
  rintro ⟨g,h⟩
  have bad : false = true := (h false false true).symm.trans (h true false true)
  contradiction

/-- A correct mixed policy that meets a work cap on all panels. -/
def Worst (trainedState : Bool) (tree : Tree) (cap : Nat) :=
  TotalAt judge trainedState mixed tree ∧ ∀ panel : Panel, ∃ answer finalState charge,
    judge.run trainedState mixed tree panel = some (answer,finalState,charge) ∧ charge.work.val ≤ cap

/-- The policy attains the optimal worst-case work in each training state. -/
theorem optimum (trainedState : Bool) :
    Worst trainedState (policy mixed) (if trainedState then 7 else 6) ∧
    ∀ tree, TotalAt judge trainedState mixed tree → ∃ answer finalState charge,
      judge.run trainedState mixed tree (true,false,true) = some (answer,finalState,charge) ∧
      ((if trainedState then 7 else 6 : Nat) : Rat) ≤ charge.work.val := by
  constructor
  · refine ⟨solves trainedState mixed,?_⟩
    rintro ⟨switchBit,leftLamp,rightLamp⟩
    exact ⟨_,_,_,interference trainedState mixed switchBit leftLamp rightLamp,by cases trainedState <;> cases switchBit <;> decide +kernel⟩
  intro tree all
  obtain ⟨answer,finalState,k,h,_⟩ := all.2 (true,false,true)
  have j := (lower all true false true h).2 rfl (by decide)
  exact ⟨_,_,_,h,by cases trainedState <;> exact j⟩

/-- An input with unequal lamps requires at least five units of mixed-assessment work. -/
theorem mixedFive (all : TotalAt judge trainedState mixed tree) (switchBit leftLamp rightLamp : Bool) (distinctLamps : leftLamp ≠ rightLamp) {charge}
    (run : judge.run trainedState mixed tree (switchBit,leftLamp,rightLamp) = some (answer,finalState,charge)) : 5 ≤ charge.work.val := by
  have j := (lower all switchBit leftLamp rightLamp run).2 rfl distinctLamps
  cases trainedState <;> cases switchBit <;> exact Rat.le_trans (by decide +kernel) j

/-- Traces with the same routing replies distinguish the same panels. -/
theorem routing {result otherResult : Tree ⊕ Option Bool} {otherTrace : List Event}
    {otherTrainedState : Bool} {otherFinalConfig : Bool × Unit}
    (firstRun : Run (basis tag) (code tag tree) panel tree (trainedState,()) trace result finalConfig costs)
    (secondRun : Run (basis tag) (code tag tree) otherPanel tree (otherTrainedState,()) otherTrace otherResult otherFinalConfig otherCosts)
    (len : trace.length = otherTrace.length)
    (answers : trace.dropLast.map Prod.snd = otherTrace.dropLast.map Prod.snd) :
    hit panel otherPanel trace = hit panel otherPanel otherTrace := by
  have actions := prefixLaw firstRun secondRun len answers
  let diff := fun a => access panel a != access otherPanel a
  change trace.any (diff ∘ Prod.fst) = otherTrace.any (diff ∘ Prod.fst)
  rw [← List.any_map,← List.any_map,actions]

/-- Offer every tree prescription from the untrained state without lessons. -/
noncomputable def baseline : PortCandidate FourCost Empty port (id : Unit → Unit) Empty Bool (fun _ => Tree) where
  interp := judge
  init := fun _ => false
  front := fun _ _ => False
  learn := fun _ a => nomatch a
  learn_front := fun _ a => nomatch a
  allowed := fun _ _ _ => True
  fee := fun _ _ _ _ => FourCost.zero

private def trainingCost : FourCost := FourCost.lesson (nq 1)

/-- Require a training lesson in the prescription and start from the same untrained state. -/
noncomputable def trained : PortCandidate FourCost Empty port (id : Unit → Unit) Unit Bool (fun _ => Tree) where
  interp := judge
  init := fun _ => false
  front := fun trainedState _ => trainedState = false
  learn := fun trainedState _ => if trainedState then none else some (true, trainingCost)
  learn_front trainedState _ _ _ h := by cases trainedState <;> first | rfl | contradiction
  allowed := fun _ demand => match demand with
    | .node .. => fun p => () ∈ p.1
  fee := fun _ _ _ _ => FourCost.zero

/-- The candidates share their initial state and interpreter. -/
theorem shared_initial_basis :
    let shared := toInterpreter FourCost.costMonoid (ports := port) (Method := fun _ => Tree)
      (ControlOf := fun _ _ => Tree) basis code use
    baseline.interp = shared ∧ trained.interp = shared ∧
      baseline.init = (fun _ => false) ∧ trained.init = (fun _ => false) :=
  ⟨rfl, rfl, rfl, rfl⟩

private def assessment (tag : Tag) : Demand Tag Empty := Demand.leaf tag

private def starts (_ : Unit) := True
private def workCap {demand : Demand Tag Empty} (n : Nat) :
    Limit FourCost (fun tag => (task tag).Input) demand := fun _ _ k => k.work.val ≤ n

private theorem workCap_down {demand : Demand Tag Empty} (n : Nat) :
    Downward FourCost.orderedCost (workCap (demand := demand) n) :=
  fun _ _ {_ _} le cap => Rat.le_trans le.2.2.1 cap

private theorem policy_call (trainedState : Bool) (tag : Tag) (switchBit leftLamp rightLamp : Bool) :
    call judge trainedState tag (policy tag) (switchBit,leftLamp,rightLamp) = some (trainedState,cell (work trainedState tag switchBit) 1) :=
  (exact_call judge).mpr ⟨trivial, _, interference trainedState tag switchBit leftLamp rightLamp, rfl⟩

private theorem baseline_mixed :
    Pass FourCost.orderedCost FourCost.peakBound (compile baseline) starts (assessment mixed) (workCap 6) (some (nq 1)) := by
  intro obs _
  refine ⟨([], fun _ _ => policy mixed, fun _ _ _ impossible => impossible.elim), trivial, fun _ _ => ⟨?_, ?_⟩⟩
  · refine ⟨false, FourCost.zero, ?_, ?_⟩
    · change some (false, FourCost.zero.add FourCost.zero) = _
      rw [FourCost.zero_add]
    · rintro tag ht ⟨switchBit,leftLamp,rightLamp⟩
      change tag = mixed at ht
      subst tag
      refine ⟨false, _, policy_call false mixed switchBit leftLamp rightLamp, ⟨?_, ?_⟩, fun _ impossible => impossible.elim⟩
      · change (FourCost.zero.add (cell (work false mixed switchBit) 1)).work.val ≤ 6
        rw [FourCost.zero_add]
        cases switchBit <;> decide +kernel
      · rintro _ ⟨rfl⟩
        exact (nq 1).property
  · intro _ _ lesson
    exact nomatch lesson

private theorem trained_prompt :
    Pass FourCost.orderedCost FourCost.peakBound (compile trained) starts (assessment (.prompt false)) (workCap 3) (some (nq 1)) := by
  intro obs _
  refine ⟨([()], fun _ _ => policy (.prompt false), fun _ _ _ impossible => impossible.elim),
    List.mem_cons_self, fun _ _ => ⟨?_, ?_⟩⟩
  · refine ⟨true, trainingCost, ?_, ?_⟩
    · change some (true, (FourCost.zero.add FourCost.zero).add trainingCost) = _
      rw [FourCost.zero_add, FourCost.zero_add]
    · rintro tag ht ⟨switchBit,leftLamp,rightLamp⟩
      change tag = .prompt false at ht
      subst tag
      refine ⟨true, _, policy_call true (.prompt false) switchBit leftLamp rightLamp, ⟨?_, ?_⟩, fun _ impossible => impossible.elim⟩
      · change (trainingCost.add (cell 3 1)).work.val ≤ 3
        decide +kernel
      · rintro _ ⟨rfl⟩
        change max (1 : Rat) 0 ≤ 1
        decide +kernel
  · rintro _ ⟨rfl⟩ lesson trainedState _ _ opened
    change trainedState = false at opened
    subst trainedState
    exact ⟨true, trainingCost, rfl, Rat.le_refl⟩

private theorem assessment_total
    (calls : ∀ panel : Panel, ∃ finalState k, call judge trainedState tag tree panel = some (finalState,k)) :
    TotalAt judge trainedState tag tree := by
  refine ⟨trivial, fun panel => ?_⟩
  obtain ⟨finalState,k,run⟩ := calls panel
  obtain ⟨_,answer,run,ok⟩ := (exact_call judge).mp run
  exact ⟨answer,finalState,k,run,ok⟩

private theorem untrained_prompt_four (all : TotalAt judge false (.prompt false) tree) {k}
    (run : judge.run false (.prompt false) tree (false,false,true) = some (answer,finalState,k)) :
    4 ≤ k.work.val := by
  obtain ⟨trace,costs,l,h,rfl⟩ := (exact_run ..).mp run
  have lamp := needs (otherPanel := (false,true,false)) all h (by decide)
  have lowerBound := bound (firstAlternative := (false,true,false)) (secondAlternative := (false,false,true)) (firstWeight := 3) (secondWeight := 0)
    h (by intro g; cases g <;> decide)
  simp only [due,lamp,ite_true,ite_self] at lowerBound
  exact lowerBound

/-- Admitted mixed and prompted assessments separate the candidates in opposite directions. -/
theorem port_incomparable :
    ¬ PortDominates FourCost.orderedCost FourCost.peakBound trained baseline (Admitted FourCost.orderedCost) ∧
    ¬ PortDominates FourCost.orderedCost FourCost.peakBound baseline trained (Admitted FourCost.orderedCost) := by
  constructor
  · intro dominates
    have pass := (dominates ⟨starts, assessment mixed, workCap 6, some (nq 1)⟩
      ⟨⟨⟨(), trivial⟩, workCap_down 6⟩, baseline_mixed⟩).2
    obtain ⟨p, allowed, plays⟩ := pass () ⟨(), trivial, rfl⟩
    obtain ⟨⟨trainedState,studyCost,study,calls⟩,ready⟩ := plays ⟨(), trivial⟩ rfl
    change () ∈ p.1 at allowed
    change Study FourCost.orderedCost (compile trained) p.1 false (FourCost.zero.add FourCost.zero) = some (trainedState,studyCost) at study
    cases lessons : p.1 with
    | nil => simp [lessons] at allowed
    | cons a rest =>
      have used : Uses () (assessment mixed) p := .inl allowed
      obtain ⟨nextState,k,learned,_⟩ := ready (nq 1) rfl () false used .start rfl
      have entered : nextState = true := by
        change some (true, trainingCost) = some (nextState,k) at learned
        exact (congrArg Prod.fst (Option.some.inj learned)).symm
      subst nextState
      rw [lessons] at study
      simp only [Study, List.foldlM_cons, learned, Option.map_some] at study
      cases rest with
      | cons b tail => contradiction
      | nil =>
        cases study
        have total := assessment_total fun panel =>
          let ⟨finalState,k,run,_,_⟩ := calls _ rfl panel
          ⟨finalState,k,run⟩
        obtain ⟨finalState,k,called,check,_⟩ := calls _ rfl (true,false,true)
        obtain ⟨_,answer,run,_⟩ := (exact_call judge).mp called
        have lowerBound := (lower total true false true run).2 rfl (by decide)
        have cap : k.work.val ≤ 6 := Rat.le_trans (FourCost.orderedCost.le_add_right _ _).2.2.1 check.1
        exact (by decide : ¬ (7 : Rat) ≤ 6) (Rat.le_trans lowerBound cap)
  · intro dominates
    have pass := (dominates ⟨starts, assessment (.prompt false), workCap 3, some (nq 1)⟩
      ⟨⟨⟨(), trivial⟩, workCap_down 3⟩, trained_prompt⟩).2
    obtain ⟨p,_,plays⟩ := pass () ⟨(), trivial, rfl⟩
    obtain ⟨⟨trainedState,studyCost,study,calls⟩,_⟩ := plays ⟨(), trivial⟩ rfl
    change Study FourCost.orderedCost (compile baseline) p.1 false (FourCost.zero.add FourCost.zero) = some (trainedState,studyCost) at study
    cases lessons : p.1 with
    | cons a _ => exact nomatch a
    | nil =>
      rw [lessons, FourCost.zero_add] at study
      cases study
      have total := assessment_total fun panel =>
        let ⟨finalState,k,run,_,_⟩ := calls _ rfl panel
        ⟨finalState,k,run⟩
      obtain ⟨finalState,k,called,check,_⟩ := calls _ rfl (false,false,true)
      obtain ⟨_,answer,run,_⟩ := (exact_call judge).mp called
      have cap : k.work.val ≤ 3 := Rat.le_trans (FourCost.orderedCost.le_add_right _ _).2.2.1 check.1
      exact (by decide : ¬ (4 : Rat) ≤ 3) (Rat.le_trans (untrained_prompt_four total run) cap)
end Lamps
end Computation
