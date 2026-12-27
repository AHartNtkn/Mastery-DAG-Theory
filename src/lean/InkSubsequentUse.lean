import InkDAG

/-! Committed returns, finite adaptive clients, and isolated replacement at a
fixed public interface. Prompt delivery and learner replies use Ink execution. -/

set_option autoImplicit false

namespace Ink.Control.SubsequentUse

open Contracts SkillModel

variable {limits : Limits}

/-- The execution contribution to the total charge of a submission. -/
def executionCost (prices : Weights) (law : Overlap.Law) (trace : Trace) : SkillCost :=
  let effort := charge prices law trace
  ⟨0, 0, effort.work, effort.live, effort.marks⟩

/-- Each standing return supplies one accepted answer before the continuation is tested. -/
def Commits {Input Answer : Type} {task : Task Input Answer}
    (representation : Representation task (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (memory : Memory limits)
    (continuation : Answer → Board limits → Prop) : Prop :=
  ∀ display : representation.ValidDisplay,
    Guarantees prices law memory display.val fun returned _ =>
      ∃ answer, representation.abstractOutput returned = some answer ∧
        task.accepts (representation.abstractInput display) answer ∧
        continuation answer returned

/-- A client chooses prompts from public history. A prompt is physically
delivered by running its signal term on the actual current board. The response
is produced by the learner's fixed standing entry. -/
structure Client (limits : Limits) (Answer History Prompt Public : Type) where
  observe : Board limits → Public
  allows : History → Public → Prompt → Prop
  signalMemory : Memory limits
  signal : Prompt → Term limits
  advance : History → Public → Prompt → Public → History
  accepts : Answer → History → Prompt → Public → Prop

section Client

variable {Answer History Prompt Public : Type}
  (client : Client limits Answer History Prompt Public) (memory : Memory limits)

/-- A permitted prompt starts its signal on the actual return. Every signal
must finish, and every resulting board must support the same standing entry.
Both phases quantify over their actual Ink traces. -/
def Round (next : Answer → History → Board limits → Prop)
    (answer : Answer) (history : History) (board : Board limits) : Prop :=
  ∀ prompt, client.allows history (client.observe board) prompt →
    Finishes client.signalMemory (State.start (client.signal prompt) board) ∧
    ∀ signalTrace signalled,
      Run client.signalMemory (State.start (client.signal prompt) board) signalTrace
        (State.returned signalled true) →
      (∃ entry ∈ memory.procedures, memory.entry = some entry ∧
        Finishes memory (State.start entry signalled)) ∧
      ∀ replyTrace returned, Submitted memory signalled replyTrace returned →
        client.accepts answer history prompt (client.observe returned) ∧
        next answer
          (client.advance history (client.observe board) prompt (client.observe returned)) returned

/-- Every permitted prompt and every possible return meet the obligations for
the given finite number of remaining rounds. -/
def Ready : Nat → Answer → History → Board limits → Prop
  | 0, _, _, _ => True
  | remaining + 1, answer, history, board =>
      Round client memory (Ready remaining) answer history board

/-- Closure under one command proves the guarantee at every finite horizon. -/
theorem ready_of_invariant (invariant : Answer → History → Board limits → Prop)
    (closed : ∀ answer history board, invariant answer history board →
      Round client memory invariant answer history board)
    (answer : Answer) (horizon : Nat) (history : History) (board : Board limits)
    (initial : invariant answer history board) :
    Ready client memory horizon answer history board := by
  induction horizon generalizing history board with
  | zero => trivial
  | succ horizon ready =>
    intro prompt allowed
    obtain ⟨signalFinishes, afterSignal⟩ := closed answer history board initial prompt allowed
    refine ⟨signalFinishes, ?_⟩
    intro signalTrace signalled delivered
    obtain ⟨responseFinishes, afterResponse⟩ := afterSignal signalTrace signalled delivered
    refine ⟨responseFinishes, ?_⟩
    intro replyTrace returned submitted
    obtain ⟨accepted, retained⟩ := afterResponse replyTrace returned submitted
    exact ⟨accepted, ready _ _ retained⟩

end Client

/-- One committed answer supports every admissible initial client history and
every finite horizon when its returned board establishes a closed invariant. -/
theorem commits_ready_of_invariant {Input Answer History Prompt Public : Type}
    {task : Task Input Answer}
    {representation : Representation task (Board limits) (Board limits)}
    {prices : Weights} {law : Overlap.Law} {memory : Memory limits}
    (client : Client limits Answer History Prompt Public)
    (admitted : Public → History → Prop)
    (invariant : Answer → History → Board limits → Prop)
    (closed : ∀ answer history board, invariant answer history board →
      Round client memory invariant answer history board)
    (initial : Commits representation prices law memory fun answer board =>
      ∀ history, admitted (client.observe board) history → invariant answer history board) :
    Commits representation prices law memory fun answer board =>
      ∀ history, admitted (client.observe board) history →
        ∀ horizon, Ready client memory horizon answer history board := by
  intro display
  obtain ⟨finishes, commits⟩ := initial display
  refine ⟨finishes, ?_⟩
  intro trace returned submitted
  obtain ⟨answer, decoded, accepted, retained⟩ := commits trace returned submitted
  exact ⟨answer, decoded, accepted, fun history allowed horizon =>
    ready_of_invariant client memory invariant closed answer horizon history returned
      (retained history allowed)⟩

/-- Charge physical prompt delivery before the subsequent response. -/
def roundCost (prices : Weights) (law : Overlap.Law) (signal reply : Trace) : SkillCost :=
  (executionCost prices law signal).add (executionCost prices law reply)

/-- Changing both phase charges to smaller ones decreases the round charge. -/
theorem roundCost_le (prices : Weights) (law : Overlap.Law)
    {signal reply signal' reply' : Trace}
    (delivery : SkillCost.le (executionCost prices law signal) (executionCost prices law signal'))
    (response : SkillCost.le (executionCost prices law reply) (executionCost prices law reply')) :
    SkillCost.le (roundCost prices law signal reply) (roundCost prices law signal' reply') :=
  SkillCost.orderedCost.add_le_add delivery response

/-- Every isolated run retains its public input and return together with its charge. -/
abbrev Check (InputView ReturnView : Type) := (InputView × ReturnView) × SkillCost

/-- A lower check has the same public observations and fits the larger charge. -/
def CheckLe {InputView ReturnView : Type} (smaller larger : Check InputView ReturnView) : Prop :=
  smaller.1 = larger.1 ∧ SkillCost.le smaller.2 larger.2

theorem CheckLe.refl {InputView ReturnView : Type} (check : Check InputView ReturnView) :
    CheckLe check check :=
  ⟨rfl, SkillCost.orderedCost.le_refl check.2⟩

theorem CheckLe.trans {InputView ReturnView : Type}
    {first middle last : Check InputView ReturnView}
    (belowMiddle : CheckLe first middle) (belowLast : CheckLe middle last) :
    CheckLe first last :=
  ⟨belowMiddle.1.trans belowLast.1, SkillCost.orderedCost.le_trans belowMiddle.2 belowLast.2⟩

/-- Matching charges compose in execution order for two successive pairs of runs. -/
theorem add_cost_le {InputView ReturnView InputView' ReturnView' : Type}
    {first candidateFirst : Check InputView ReturnView}
    {second candidateSecond : Check InputView' ReturnView'}
    (firstMatch : CheckLe candidateFirst first) (secondMatch : CheckLe candidateSecond second) :
    SkillCost.le (candidateFirst.2.add candidateSecond.2) (first.2.add second.2) :=
  SkillCost.orderedCost.add_le_add firstMatch.2 secondMatch.2

section Replacement

variable {Tag : Type} {Input Output : Tag → Type} {InputView ReturnView : Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
  (observeInput : (tag : Tag) → (representations tag).ValidDisplay → InputView)
  (observeReturn : Board limits → ReturnView)
  (prices : Weights) (law : Overlap.Law) (capacity : Nat)

/-- All actual runs for a fixed preparation, paired with the observations an
isolated client receives at its interface. -/
def checks (organization : DAG.Organization limits) (preparation : SkillCost)
    (check : Check InputView ReturnView) : Prop :=
  ∃ (tag : Tag) (display : (representations tag).ValidDisplay) (trace : Trace) (returned : Board limits),
    Submitted organization.memory display.val trace returned ∧
      check = ((observeInput tag display, observeReturn returned),
        preparation.add (executionCost prices law trace))

/-- The study derivation and standing guarantee hold for one entire organization. -/
def Prepared (organization : DAG.Organization limits) (preparation : SkillCost) : Prop :=
  DAG.Prepares prices capacity organization preparation ∧
    Study.Solves representations prices law organization.memory

/-- A limit tests all isolated runs of a single successful preparation. -/
def Passes (organization : DAG.Organization limits) (limit : Check InputView ReturnView → Prop) : Prop :=
  ∃ preparation, Prepared representations prices law capacity organization preparation ∧
    Order.Includes limit (checks representations observeInput observeReturn prices law organization preparation)

/-- Preserving passage for every downward limit is equivalent to finding one
successful candidate preparation per successful baseline preparation. Every
candidate run must then have a matching observation at no larger charge. -/
theorem passes_downward_iff
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (observeBaselineInput : (tag : Tag) → (baselineRepresentations tag).ValidDisplay → InputView)
    (observeBaselineReturn : Board limits → ReturnView)
    (candidate baseline : DAG.Organization limits) :
    (∀ limit : Check InputView ReturnView → Prop, Order.Lower CheckLe limit →
      Passes baselineRepresentations observeBaselineInput observeBaselineReturn prices law capacity baseline limit →
      Passes representations observeInput observeReturn prices law capacity candidate limit) ↔
    ∀ baselinePreparation, Prepared baselineRepresentations prices law capacity baseline baselinePreparation →
      ∃ candidatePreparation, Prepared representations prices law capacity candidate candidatePreparation ∧
        ∀ candidateCheck,
          checks representations observeInput observeReturn prices law candidate candidatePreparation candidateCheck →
          ∃ baselineCheck,
            checks baselineRepresentations observeBaselineInput observeBaselineReturn prices law
              baseline baselinePreparation baselineCheck ∧ CheckLe candidateCheck baselineCheck := by
  let baselineChecks := checks baselineRepresentations observeBaselineInput observeBaselineReturn prices law baseline
  constructor
  · intro preserves baselinePreparation prepared
    have lower : Order.Lower CheckLe (Order.Hull CheckLe (baselineChecks baselinePreparation)) := by
      rintro point upper below ⟨matchCheck, isRun, matched⟩
      exact ⟨matchCheck, isRun, CheckLe.trans below matched⟩
    have baselinePasses :
        Passes baselineRepresentations observeBaselineInput observeBaselineReturn prices law capacity baseline
          (Order.Hull CheckLe (baselineChecks baselinePreparation)) :=
      ⟨baselinePreparation, prepared, fun check isRun => ⟨check, isRun, CheckLe.refl check⟩⟩
    exact preserves _ lower baselinePasses
  · intro covers limit lower
    rintro ⟨baselinePreparation, prepared, meetsLimit⟩
    obtain ⟨candidatePreparation, prepared', matchedRuns⟩ := covers baselinePreparation prepared
    refine ⟨candidatePreparation, prepared', ?_⟩
    intro check isRun
    obtain ⟨baselineCheck, baselineRun, below⟩ := matchedRuns check isRun
    exact lower check baselineCheck below (meetsLimit baselineCheck baselineRun)

end Replacement

end Ink.Control.SubsequentUse
