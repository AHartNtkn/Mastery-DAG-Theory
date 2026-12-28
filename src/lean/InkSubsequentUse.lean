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

section ClientRuns

variable {Answer History Prompt Public : Type}
  (client : Client limits Answer History Prompt Public)
  (prices : Weights) (law : Overlap.Law)

/-- The effort of learning an organization, as a charge to add to those of its use. -/
def Studied (organization : DAG.Organization limits) (preparation : SkillCost) : Prop :=
  ∃ learning, DAG.Prepares organization learning ∧
    preparation = ⟨learning.total, learning.hardest, 0, 0, 0⟩

/-- The same acquired signalling repertoire is used throughout the session.
Every signal entry is a skill that has been learned. -/
def SignalPrepared (preparation : SkillCost) : Prop :=
  ∃ (organization : DAG.Organization limits) (entry : Term limits),
    organization.memory entry = client.signalMemory ∧
    Studied organization preparation ∧
    ∀ prompt, client.signal prompt ∈ organization.vertices

/-- An actual round, with the physical delivery and actual reply both charged. -/
def RoundRun (memory : Memory limits) (history : History) (board : Board limits)
    (prompt : Prompt) (returned : Board limits) (cost : SkillCost) : Prop :=
  client.allows history (client.observe board) prompt ∧
  ∃ signalTrace signalled replyTrace,
    Run client.signalMemory (State.start (client.signal prompt) board) signalTrace
      (State.returned signalled true) ∧
    Submitted memory signalled replyTrace returned ∧
    cost = roundCost prices law signalTrace replyTrace

/-- A public transcript contains the commands and their observed replies.
The total accumulates from the charge already incurred on entry. -/
inductive ClientRun (memory : Memory limits) :
    History → Board limits → SkillCost → List (Prompt × Public) → SkillCost → Prop where
  | done {history board cost} : ClientRun memory history board cost [] cost
  | step {history board cost prompt returned roundCharge transcript total}
      (actual : RoundRun client prices law memory history board prompt returned roundCharge)
      (later : ClientRun memory
        (client.advance history (client.observe board) prompt (client.observe returned))
        returned (cost.add roundCharge) transcript total) :
      ClientRun memory history board cost ((prompt, client.observe returned) :: transcript) total

/-- The initial charge pays for both preparations once and records the actual
initial standing run. Subsequent rounds incur only their actual execution. -/
def PreparedClientRun (learner : DAG.Organization limits) (entry : Term limits)
    (signalPreparation learnerPreparation : SkillCost)
    (decode : Board limits → Option Answer) (answer : Answer)
    (history : History) (input : Board limits) (initialView : Public)
    (transcript : List (Prompt × Public)) (total : SkillCost) : Prop :=
  SignalPrepared client signalPreparation ∧
  Studied learner learnerPreparation ∧
  ∃ trace returned,
    Submitted (learner.memory entry) input trace returned ∧
    decode returned = some answer ∧
    client.observe returned = initialView ∧
    ClientRun client prices law (learner.memory entry) history returned
      ((learnerPreparation.add signalPreparation).add (executionCost prices law trace))
      transcript total

/-- Related states agree on what the client can see. Each actual candidate
round admits a baseline round at the same command, with a related return and
a charge at least as large. This premise concerns every successive state. -/
def Simulates (candidate baseline : Memory limits)
    (related : Board limits → Board limits → Prop) : Prop :=
  (∀ first second, related first second → client.observe first = client.observe second) ∧
  ∀ history first second, related first second →
    ∀ prompt returned candidateCharge,
      RoundRun client prices law candidate history first prompt returned candidateCharge →
      ∃ baselineReturned baselineCharge,
        RoundRun client prices law baseline history second prompt baselineReturned baselineCharge ∧
        related returned baselineReturned ∧
        SkillCost.le candidateCharge baselineCharge

/-- Matching actual rounds yields a matching whole adaptive transcript and
preserves the order on cumulative charges. Initial charges may already
include preparation and the first standing run. -/
theorem clientRun_match {candidate baseline : Memory limits}
    {related : Board limits → Board limits → Prop}
    (simulation : Simulates client prices law candidate baseline related)
    {history : History} {first second : Board limits}
    {candidateInitial baselineInitial candidateTotal : SkillCost}
    {transcript : List (Prompt × Public)}
    (paired : related first second) (initialCost : SkillCost.le candidateInitial baselineInitial)
    (actual : ClientRun client prices law candidate history first candidateInitial transcript candidateTotal) :
    ∃ baselineTotal,
      ClientRun client prices law baseline history second baselineInitial transcript baselineTotal ∧
      SkillCost.le candidateTotal baselineTotal := by
  induction actual generalizing second baselineInitial with
  | done => exact ⟨_, .done, initialCost⟩
  | @step history board cost prompt returned roundCharge transcript total actual later ih =>
    obtain ⟨baselineReturned, baselineCharge, ran, pairedReturn, cheaper⟩ :=
      simulation.2 history board second paired prompt returned roundCharge actual
    have before := simulation.1 board second paired
    have after := simulation.1 returned baselineReturned pairedReturn
    have prefixCost : SkillCost.le (cost.add roundCharge) (baselineInitial.add baselineCharge) :=
      SkillCost.orderedCost.add_le_add initialCost cheaper
    obtain ⟨baselineTotal, tail, totalCost⟩ := ih pairedReturn prefixCost
    have baselineTail : ClientRun client prices law baseline
        (client.advance history (client.observe second) prompt (client.observe baselineReturned))
        baselineReturned (baselineInitial.add baselineCharge) transcript baselineTotal := by
      simpa only [before, after] using tail
    refine ⟨baselineTotal, ?_, totalCost⟩
    simpa only [after] using (ClientRun.step ran baselineTail)

/-- One baseline and one candidate preparation serve all valid candidate
displays. Initial matching supplies a baseline display of the same semantic
input, the same committed answer, and a related actual return. The shared
client preparation is charged once on each side. Client observations and
selection come from the external interface. The match covers successful
transcripts and makes no claim about unaided retrieval. -/
theorem preparedClientRun_match {Input : Type} {task : Task Input Answer}
    (candidateRepresentation baselineRepresentation :
      Representation task (Board limits) (Board limits))
    {candidate baseline : DAG.Organization limits}
    {candidateEntry baselineEntry : Term limits} {signalPreparation candidatePreparation baselinePreparation : SkillCost}
    (baselinePrepared : Studied baseline baselinePreparation)
    {related : Board limits → Board limits → Prop}
    (simulation : Simulates client prices law (candidate.memory candidateEntry)
      (baseline.memory baselineEntry) related)
    (initialMatch : ∀ (display : candidateRepresentation.ValidDisplay) trace returned answer,
      Submitted (candidate.memory candidateEntry) display.val trace returned →
      candidateRepresentation.abstractOutput returned = some answer →
      ∃ (baselineDisplay : baselineRepresentation.ValidDisplay) (baselineTrace : Trace)
        (baselineReturned : Board limits),
        baselineRepresentation.abstractInput baselineDisplay =
          candidateRepresentation.abstractInput display ∧
        Submitted (baseline.memory baselineEntry) baselineDisplay.val baselineTrace baselineReturned ∧
        baselineRepresentation.abstractOutput baselineReturned = some answer ∧
        related returned baselineReturned ∧
        SkillCost.le
          ((candidatePreparation.add signalPreparation).add (executionCost prices law trace))
          ((baselinePreparation.add signalPreparation).add (executionCost prices law baselineTrace)))
    (candidateCommits : Commits candidateRepresentation prices law
      (candidate.memory candidateEntry) (fun _ _ => True))
    (display : candidateRepresentation.ValidDisplay)
    {answer : Answer} {history : History} {initialView : Public}
    {transcript : List (Prompt × Public)} {candidateTotal : SkillCost}
    (actual : PreparedClientRun client prices law candidate candidateEntry
      signalPreparation candidatePreparation candidateRepresentation.abstractOutput answer
      history display.val initialView transcript candidateTotal) :
    task.accepts (candidateRepresentation.abstractInput display) answer ∧
    ∃ (baselineDisplay : baselineRepresentation.ValidDisplay) (baselineTotal : SkillCost),
      baselineRepresentation.abstractInput baselineDisplay =
        candidateRepresentation.abstractInput display ∧
      PreparedClientRun client prices law baseline baselineEntry
        signalPreparation baselinePreparation baselineRepresentation.abstractOutput answer
        history baselineDisplay.val initialView transcript baselineTotal ∧
      SkillCost.le candidateTotal baselineTotal := by
  obtain ⟨signalPrepared, _, trace, returned, submitted, decoded, observed, later⟩ := actual
  obtain ⟨committed, commitment, accepted, _⟩ :=
    (candidateCommits display).2 trace returned submitted
  have answerEq : committed = answer := Option.some.inj (commitment.symm.trans decoded)
  obtain ⟨baselineDisplay, baselineTrace, baselineReturned, inputEq, baselineSubmitted,
      baselineDecoded, paired, cheaper⟩ := initialMatch display trace returned answer submitted decoded
  obtain ⟨baselineTotal, baselineLater, totalCost⟩ :=
    clientRun_match client prices law simulation paired cheaper later
  have baselineObserved := (simulation.1 returned baselineReturned paired).symm.trans observed
  exact ⟨answerEq ▸ accepted, baselineDisplay, baselineTotal, inputEq,
    ⟨signalPrepared, baselinePrepared, baselineTrace, baselineReturned, baselineSubmitted,
      baselineDecoded, baselineObserved, baselineLater⟩, totalCost⟩

/-- Readiness requires the supplied limit on every actual finite prefix through
the given horizon, starting with charges already incurred. The transfer theorem
separately requires downward closure. -/
def ReadyWithin (memory : Memory limits) (horizon : Nat) (answer : Answer)
    (history : History) (board : Board limits) (initial : SkillCost)
    (limit : List (Prompt × Public) → SkillCost → Prop) : Prop :=
  Ready client memory horizon answer history board ∧
    ∀ transcript total, transcript.length ≤ horizon →
      ClientRun client prices law memory history board initial transcript total →
      limit transcript total

/-- A successor-state simulation transports the client's cumulative cost
limit. The candidate must independently guarantee every permitted round. -/
theorem readyWithin_of_simulation {candidate baseline : Memory limits}
    {related : Board limits → Board limits → Prop}
    (simulation : Simulates client prices law candidate baseline related)
    {history : History} {first second : Board limits} {answer : Answer} {horizon : Nat}
    {candidateInitial baselineInitial : SkillCost}
    {limit : List (Prompt × Public) → SkillCost → Prop}
    (lower : ∀ transcript, Order.Lower SkillCost.le (limit transcript))
    (paired : related first second) (initialCost : SkillCost.le candidateInitial baselineInitial)
    (ready : Ready client candidate horizon answer history first)
    (baselineReady : ReadyWithin client prices law baseline horizon answer history second baselineInitial limit) :
    ReadyWithin client prices law candidate horizon answer history first candidateInitial limit := by
  refine ⟨ready, ?_⟩
  intro transcript total within actual
  obtain ⟨baselineTotal, baselineRun, cheaper⟩ :=
    clientRun_match client prices law simulation paired initialCost actual
  exact lower transcript total baselineTotal cheaper
    (baselineReady.2 transcript baselineTotal within baselineRun)

end ClientRuns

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
  (prices : Weights) (law : Overlap.Law)

/-- All actual runs for a fixed preparation, paired with the observations an
isolated client receives at its interface. -/
def checks (organization : DAG.Organization limits) (entry : Term limits) (preparation : SkillCost)
    (check : Check InputView ReturnView) : Prop :=
  ∃ (tag : Tag) (display : (representations tag).ValidDisplay) (trace : Trace) (returned : Board limits),
    Submitted (organization.memory entry) display.val trace returned ∧
      check = ((observeInput tag display, observeReturn returned),
        preparation.add (executionCost prices law trace))

/-- The study derivation and standing guarantee hold for one entire organization. -/
def Prepared (organization : DAG.Organization limits) (entry : Term limits) (preparation : SkillCost) : Prop :=
  Studied organization preparation ∧
    Study.Solves representations prices law (organization.memory entry)

/-- A limit tests all isolated runs of a single successful preparation. -/
def Passes (organization : DAG.Organization limits) (entry : Term limits) (limit : Check InputView ReturnView → Prop) : Prop :=
  ∃ preparation, Prepared representations prices law organization entry preparation ∧
    Order.Includes limit (checks representations observeInput observeReturn prices law organization entry preparation)

/-- Preserving passage for every downward limit is equivalent to finding one
successful candidate preparation per successful baseline preparation. Every
candidate run must then have a matching observation at no larger charge. -/
theorem passes_downward_iff
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (observeBaselineInput : (tag : Tag) → (baselineRepresentations tag).ValidDisplay → InputView)
    (observeBaselineReturn : Board limits → ReturnView)
    (candidate baseline : DAG.Organization limits) (candidateEntry baselineEntry : Term limits) :
    (∀ limit : Check InputView ReturnView → Prop, Order.Lower CheckLe limit →
      Passes baselineRepresentations observeBaselineInput observeBaselineReturn prices law baseline baselineEntry limit →
      Passes representations observeInput observeReturn prices law candidate candidateEntry limit) ↔
    ∀ baselinePreparation, Prepared baselineRepresentations prices law baseline baselineEntry baselinePreparation →
      ∃ candidatePreparation, Prepared representations prices law candidate candidateEntry candidatePreparation ∧
        ∀ candidateCheck,
          checks representations observeInput observeReturn prices law candidate
            candidateEntry candidatePreparation candidateCheck →
          ∃ baselineCheck,
            checks baselineRepresentations observeBaselineInput observeBaselineReturn prices law
              baseline baselineEntry baselinePreparation baselineCheck ∧ CheckLe candidateCheck baselineCheck := by
  let baselineChecks := checks baselineRepresentations observeBaselineInput observeBaselineReturn prices law
    baseline baselineEntry
  constructor
  · intro preserves baselinePreparation prepared
    have lower : Order.Lower CheckLe (Order.Hull CheckLe (baselineChecks baselinePreparation)) := by
      rintro point upper below ⟨matchCheck, isRun, matched⟩
      exact ⟨matchCheck, isRun, CheckLe.trans below matched⟩
    have baselinePasses :
        Passes baselineRepresentations observeBaselineInput observeBaselineReturn prices law baseline baselineEntry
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
