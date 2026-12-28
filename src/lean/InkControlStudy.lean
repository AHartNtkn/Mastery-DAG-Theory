import InkExecution
import InkInstallation

/-! Acquisition and family assessment for the controller in
`docs/research/responses/ink-cognitive-control.md`. Ordinary Ink intervals and
whole-prefix preparation follow `InkMachine` and `InkPreparation`. The
recognition law supplies execution rivalry prices. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits}

/-- A study outline tracks attention to decisions as well as physical activity.
A physical outline tracks physical activity alone. -/
inductive Mode where
  | study
  | physical

/-- The focus charge is attention to a local decision within a new study outline.
Rows and cases can be inscribed serially. A sweep or call holds its control in
focus during the child outline. A repeated installed key still requires focus
in study mode. Intact reused code uses its physical outline even if splicing
changes an installation key. -/
def decisionFocus (prices : Weights) (mode : Mode) : Nat :=
  match mode with
  | .study => prices.focus
  | .physical => 0

/-- The decision a new instruction asks the learner to learn. Physical practice of
a mastered procedure asks for none. -/
def decision (mode : Mode) (key : Installation.Key limits) : List (Installation.Key limits) :=
  match mode with
  | .study => [key]
  | .physical => []

open Classical in
/-- The distinct continuations written in a branch. -/
noncomputable def distinctArms {field : Field limits} (cases : Cases field)
    (arms : {observed // observed ∈ cases.samples} → Term limits) : List (Term limits) :=
  (cases.samples.attach.map arms).eraseDups

/-- A scope is the set of boards on entry to a piece of a procedure. -/
abbrev Scope (limits : Limits) := Board limits → Prop

/-- Boards at the next instruction after a given reply to the current procedure. -/
def After (memory : Memory limits) (scope : Scope limits) (term : Term limits)
    (reply : Bool) : Scope limits :=
  fun board => ∃ input, scope input ∧ Runs memory term input board reply

/-- A sweep head is reached on entry or after successive committing iterations. -/
inductive SweepHead (memory : Memory limits) (scope : Scope limits)
    (sensor : Sensor limits) (body : Term limits) : Scope limits where
  | entry {board} : scope board → SweepHead memory scope sensor body board
  | advance {board next} : SweepHead memory scope sensor body board →
      sees board sensor = true → Runs memory body board next true →
      SweepHead memory scope sensor body next

/-- Boards entering a distinct, explicitly written arm. -/
def ArmScope (scope : Scope limits) {field : Field limits} (cases : Cases field)
    (arms : {observed // observed ∈ cases.samples} → Term limits)
    (arm : Term limits) : Scope limits :=
  fun board => scope board ∧
    ∃ observed, field.observe board = observed.val ∧ arms observed = arm

/-- Entry boards of finite completed executions, on either reply. -/
def Completed (memory : Memory limits) (term : Term limits) : Scope limits :=
  fun input => ∃ board reply, Runs memory term input board reply

/-- A preparation derivation is one way of studying a term from its entry scope.
It lists the decisions the learner still has to learn, the physical work of the
outline and its peak momentary load. Earlier mastery licenses calls and intact
reuse, whose decisions are not learned again. The resulting mastery determines
the boards reached during the term's use. -/
inductive Derives (prices : Weights) (earlier resulting : Memory limits) :
    Mode → Scope limits → Term limits → List (Installation.Key limits) → Nat → Nat → Prop where
  | stop {mode scope} : Derives prices earlier resulting mode scope .stop [] 0 0
  | decline {mode scope} :
      Derives prices earlier resulting mode scope .decline [] prices.tick 0
  | move {mode scope step rest learned work peak}
      (tail : Derives prices earlier resulting mode
        (fun board => ∃ input, scope input ∧ board = { input with pos := shift input.pos step.val })
        rest learned work peak) :
      Derives prices earlier resulting mode scope (.move step rest) learned
        (prices.tick * (Ink.walk (limits := limits)).ticks + work) peak
  | lookup {mode scope table rest learned work peak}
      (tail : Derives prices earlier resulting mode
        (fun board => ∃ input, scope input ∧ fill table input = some board) rest learned work peak) :
      Derives prices earlier resulting mode scope (.inferAt table rest)
        (decision mode (.lookup table) ++ learned)
        (prices.tick * (Ink.lookup table).ticks + work)
        (max (prices.slot * (Ink.lookup table).shared + decisionFocus prices mode) peak)
  | occupied {mode scope offset rest learned work peak}
      (tail : Derives prices earlier resulting mode
        (fun board => scope board ∧ sees board (.occupied offset) = true) rest learned work peak) :
      Derives prices earlier resulting mode scope (.occupied offset rest)
        (decision mode (.occupied offset rest) ++ learned)
        (prices.tick * 2 + work)
        (max (prices.slot + decisionFocus prices mode) peak)
  | branch {mode scope} {field : Field limits} {cases : Cases field}
      {arms : {observed // observed ∈ cases.samples} → Term limits}
      {learned : Term limits → List (Installation.Key limits)} {work peak : Term limits → Nat}
      (allowed : BranchAllowed field cases arms)
      (armPreparation : ∀ arm ∈ distinctArms cases arms, Derives prices earlier resulting mode
        (ArmScope scope cases arms arm) arm (learned arm) (work arm) (peak arm)) :
      Derives prices earlier resulting mode scope (.branch field cases arms)
        (decision mode (.branch field cases arms) ++ (distinctArms cases arms).flatMap learned)
        (prices.tick * (field.sites.length + 1) +
          ((distinctArms cases arms).map work).sum)
        (max (prices.slot * field.sites.length +
          decisionFocus prices mode)
          ((distinctArms cases arms).foldr (fun arm load => max (peak arm) load) 0))
  | sweep {mode scope sensor body rest bodyLearned bodyWork bodyPeak restLearned restWork restPeak}
      (child : Derives prices earlier resulting mode
        (fun board => SweepHead resulting scope sensor body board ∧ sees board sensor = true)
        body bodyLearned bodyWork bodyPeak)
      (tail : Derives prices earlier resulting mode
        (fun board => SweepHead resulting scope sensor body board ∧ sees board sensor = false)
        rest restLearned restWork restPeak) :
      Derives prices earlier resulting mode scope (.sweep sensor body rest)
        (decision mode (.sweep sensor body rest) ++ (bodyLearned ++ restLearned))
        (prices.tick * ((Ink.test sensor .stop).ticks + (Ink.resumeAt sensor .stop).ticks) +
          bodyWork + restWork)
        (max (prices.slot + decisionFocus prices mode + bodyPeak) restPeak)
  | recall {mode scope field}
      (allowed : field.sites.length ≤ limits.arity) :
      Derives prices earlier resulting mode scope (.recall field) (decision mode (.recall field))
        (prices.tick * (field.sites.length + 1))
        (prices.slot * field.sites.length + decisionFocus prices mode)
  | call {mode scope target onSuccess onDecline targetWork targetPeak successLearned successWork
      successPeak declineLearned declineWork declinePeak}
      (known : target ∈ earlier.procedures)
      (callee : Derives prices earlier resulting .physical scope target [] targetWork targetPeak)
      (success : Derives prices earlier resulting mode (After resulting scope target true)
        onSuccess successLearned successWork successPeak)
      (decline : Derives prices earlier resulting mode (After resulting scope target false)
        onDecline declineLearned declineWork declinePeak) :
      Derives prices earlier resulting mode scope (.call target onSuccess onDecline)
        (decision mode (.call target onSuccess onDecline) ++ (successLearned ++ declineLearned))
        (prices.tick * 2 + targetWork + successWork + declineWork)
        (max (prices.slot + decisionFocus prices mode + targetPeak) (max successPeak declinePeak))
  | reuse {scope} {source : Ink.Code limits} {rest sourceWork sourcePeak learned work peak}
      (invoked : ∃ board, scope board)
      (known : Term.ofCode source ∈ earlier.procedures)
      (outline : Derives prices earlier resulting .physical scope (Term.ofCode source)
        [] sourceWork sourcePeak)
      (tail : Derives prices earlier resulting .study
        (After resulting scope (Term.ofCode source) true) rest learned work peak) :
      Derives prices earlier resulting .study scope (Term.splice source rest) learned
        (sourceWork + work) (max sourcePeak peak)

/-- Installing an acquired term leaves existing procedures and the entry available. -/
def install (memory : Memory limits) (term : Term limits) : Memory limits :=
  { memory with procedures := term :: memory.procedures }

/-- The memory before any study. -/
def empty : Memory limits := ⟨[], none⟩

/-- The effort of learning one skill when `earlier` is mastered. The learner works
through the physical outline and binds each distinct decision that is new to the
skill and absent from every mastered procedure. Different ways of studying the
skill can take different efforts, including those that make no use of mastery. -/
def LearnsAt (prices : Weights) (earlier : Memory limits) (term : Term limits) (effort : Nat) : Prop :=
  ∃ learned work peak,
    Derives prices earlier (install earlier term) .study (Completed (install earlier term) term)
      term learned work peak ∧
    effort = work + prices.bind *
      Installation.weight (Installation.unmastered earlier.procedures learned)

/-- Altering the alternatives of a local lookup cannot change its inscription
peak when the number of read ports and the continuation peak agree. The two
continuation derivations are required separately, since changing the lookup
can change the boards that reach them. The number of rows is paid for as learning effort. -/
theorem Derives.lookup_peak_eq {prices : Weights} {earlier resulting : Memory limits}
    {mode : Mode} {firstScope secondScope : Scope limits} {first second : Table limits}
    {firstRest secondRest : Term limits}
    {firstLearned secondLearned : List (Installation.Key limits)} {firstWork secondWork peak : Nat}
    (sameWidth : first.inputs.length = second.inputs.length)
    (firstTail : Derives prices earlier resulting mode
      (fun board => ∃ input, firstScope input ∧ fill first input = some board) firstRest firstLearned firstWork peak)
    (secondTail : Derives prices earlier resulting mode
      (fun board => ∃ input, secondScope input ∧ fill second input = some board) secondRest secondLearned secondWork peak) :
    ∃ firstDecisions secondDecisions firstTotal secondTotal commonPeak,
      Derives prices earlier resulting mode firstScope (.inferAt first firstRest) firstDecisions firstTotal commonPeak ∧
        Derives prices earlier resulting mode secondScope (.inferAt second secondRest) secondDecisions secondTotal commonPeak := by
  have sameLoad : (Ink.lookup first).shared = (Ink.lookup second).shared := by
    simp only [Ink.lookup, sameWidth]
  have firstOutline := Derives.lookup (table := first) firstTail
  have secondOutline := Derives.lookup (table := second) secondTail
  rw [← sameLoad] at secondOutline
  exact ⟨_, _, _, _, _, firstOutline, secondOutline⟩

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- A settled memory serves the whole family from its standing entry. -/
def Solves (prices : Weights) (law : Overlap.Law) (memory : Memory limits) : Prop :=
  ∀ tag (display : (representations tag).ValidDisplay),
    Guarantees prices law memory display.val fun output _ =>
      (representations tag).concreteTask.accepts display
        ((representations tag).abstractOutput output)

end Family

end Ink.Control.Study
