import InkControlPruning

/-! Direct study of a standalone entry and comparison with a longer preparation. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits}

/-- A standalone term contains neither a call nor an open recall, including in
every arm and sweep body. -/
def Term.Standalone : Term limits → Prop
  | .stop | .decline => True
  | .move _ rest | .inferAt _ rest | .occupied _ rest => rest.Standalone
  | .branch _ _ arms => ∀ observed, (arms observed).Standalone
  | .sweep _ body rest => body.Standalone ∧ rest.Standalone
  | .call _ _ _ | .recall _ => False
termination_by structural term => term

private def Consequence.Standalone : Consequence limits → Prop
  | .enter term | .deposit _ _ term => term.Standalone
  | .iterate _ body rest => body.Standalone ∧ rest.Standalone
  | .reply _ | .stuck => True

private def Frame.Standalone : Frame limits → Prop
  | .sweep _ body rest => body.Standalone ∧ rest.Standalone
  | .call _ _ => False

private def State.Standalone (state : State limits) : Prop :=
  state.current.Standalone ∧ ∀ frame ∈ state.stack, frame.Standalone

private theorem standalone_enter {term : Term limits} (standalone : term.Standalone) :
    (enter term).Standalone := by
  cases term with
  | inferAt table rest =>
    simp only [enter]
    split
    · split <;> exact standalone
    · exact standalone
  | _ => exact standalone

private theorem standalone_take {board : Board limits} {stack : List (Frame limits)}
    {response : Consequence limits} (current : response.Standalone)
    (held : ∀ frame ∈ stack, frame.Standalone) :
    (State.take board stack response).Standalone := by
  cases response with
  | iterate sensor body rest =>
    refine ⟨standalone_enter current.1, ?_⟩
    intro frame present
    rcases List.mem_cons.mp present with rfl | present
    · exact current
    · exact held frame present
  | _ => exact ⟨current, held⟩

private theorem standalone_finishDeposit {board : Board limits} {stack : List (Frame limits)}
    {target : Offset limits} {glyph : Glyph limits} {rest : Term limits} {ticks slots : Nat}
    (restStandalone : rest.Standalone) (held : ∀ frame ∈ stack, frame.Standalone) :
    (finishDeposit board stack target glyph rest ticks slots).2.Standalone := by
  unfold finishDeposit
  split
  · exact ⟨standalone_enter restStandalone, held⟩
  · exact ⟨True.intro, held⟩

private theorem standalone_lookup {memory : Memory limits} {board : Board limits}
    {stack : List (Frame limits)} {table : Table limits} {rest : Term limits}
    (restStandalone : rest.Standalone) (held : ∀ frame ∈ stack, frame.Standalone) :
    (lookupResult memory table rest board stack).2.Standalone := by
  unfold lookupResult lookupResponse
  split
  · exact standalone_finishDeposit restStandalone held
  · exact ⟨True.intro, held⟩

private theorem standalone_branch {board : Board limits} {field : Field limits}
    {cases : Cases field} {arms : {sample // sample ∈ cases.samples} → Term limits}
    (standalone : (Term.branch field cases arms).Standalone) :
    (branchResponse field cases arms board).Standalone := by
  unfold branchResponse
  split
  · exact standalone_enter (standalone _)
  · exact True.intro

private theorem standalone_sweep {board : Board limits} {sensor : Sensor limits} {body rest : Term limits}
    (standalone : (Term.sweep sensor body rest).Standalone) :
    (sweepResponse sensor body rest board).Standalone := by
  unfold sweepResponse sweepCase
  split
  · exact standalone
  · exact standalone_enter standalone.2

private theorem Step.standalone {memory : Memory limits} {state next : State limits}
    {interval : Interval} (stepped : Step memory state interval next) (standalone : state.Standalone) :
    next.Standalone := by
  obtain ⟨current, held⟩ := standalone
  cases stepped with
  | move _ _ _ rest => exact ⟨standalone_enter (term := rest) current, held⟩
  | decline => exact ⟨True.intro, held⟩
  | lookup _ _ _ rest => exact standalone_lookup (rest := rest) current held
  | deposit _ _ _ _ rest => exact standalone_finishDeposit (rest := rest) current held
  | occupied board _ offset rest =>
    apply standalone_take (board := board) _ held
    unfold occupiedResponse occupiedCase
    split
    · exact standalone_enter (term := rest) current
    · exact True.intro
  | branch => exact standalone_take (standalone_branch current) held
  | sweep => exact standalone_take (standalone_sweep current) held
  | call => exact current.elim
  | resumeCall _ _ onSuccess onDecline _ =>
    exact (show False from held (.call onSuccess onDecline) (List.mem_cons_self)).elim
  | resumeSweep _ _ sensor body rest accepted =>
    refine ⟨?_, fun frame present => held frame (List.mem_cons_of_mem _ present)⟩
    cases accepted
    · exact True.intro
    · exact held (.sweep sensor body rest) List.mem_cons_self
  | «recall» => exact current.elim
  | recallMiss => exact current.elim

private theorem Run.standalone {memory : Memory limits} {state next : State limits}
    {trace : Trace} (ran : Run memory state trace next) (standalone : state.Standalone) :
    next.Standalone := by
  induction ran with
  | refl => exact standalone
  | step head _ tail => exact tail (head.standalone standalone)

/-- A standalone entry retains execution access on every board in any memory. -/
theorem Term.Standalone.retainsAccess {term : Term limits} (standalone : term.Standalone)
    (memory : Memory limits) (board : Board limits) :
    RetainsAccess memory (State.start term board) := by
  intro trace state ran
  have current := (ran.standalone ⟨standalone_enter standalone, by simp [State.start]⟩).1
  change state.current.Standalone at current
  cases value : state.current with
  | enter instruction =>
    rw [value] at current
    cases instruction <;> first | exact True.intro | exact current.elim
  | _ => exact True.intro

end Ink.Control

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits}

private theorem Schedule.permitted_procedures {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {preparation : SkillCost}
    (schedule : Schedule prices capacity permits before steps final preparation)
    (permittedBefore : ∀ term ∈ before.procedures, permits term) :
    ∀ term ∈ final.procedures, permits term := by
  induction schedule with
  | done => exact permittedBefore
  | next change _ later =>
    apply later
    intro term known
    cases change with
    | acquire permitted _ _ _ =>
      rcases List.mem_cons.mp known with rfl | earlier
      · exact permitted
      · exact permittedBefore term earlier
    | link _ _ => exact permittedBefore term known

private theorem Schedule.maintains_capacity {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {preparation : SkillCost}
    (schedule : Schedule prices capacity permits before steps final preparation)
    (fitsBefore : Fits capacity before) : Fits capacity final := by
  induction schedule with
  | done => exact fitsBefore
  | next change _ later =>
    apply later
    cases change with
    | acquire _ _ fits _ => exact fits
    | link => exact fitsBefore

private theorem empty_fits (capacity : Nat) : Fits capacity (empty : Memory limits) := by
  have noAddress (address : {value // value ∈ (empty : Memory limits).addresses}) : False := by
    simpa [empty, Memory.addresses] using address.property
  exact ⟨fun address => (noAddress address).elim, fun {address} => (noAddress address).elim⟩

/-- Acquiring a term from empty memory and linking it pays for its cold outline,
its decision keys, and the standing link. -/
theorem Schedule.direct {prices : Weights} {capacity : Nat} {permits : Term limits → Prop}
    {entry : Term limits} {work peak : Nat}
    (permitted : permits entry) (fits : Fits capacity (install empty entry))
    (cold : Derives prices empty (install empty entry) .study
      (Completed (install empty entry) entry) entry work peak) :
    Schedule prices capacity permits empty [.acquire entry, .link entry]
      ⟨[entry], some entry⟩
      ⟨work + installationIncrement prices empty entry + (prices.tick + prices.bind), max peak (prices.slot + prices.focus), 0, 0, 0⟩ := by
  simpa [linkCharge, SkillCost.studyCharge, SkillCost.add, SkillCost.zero, install, empty] using
    Schedule.next (.acquire permitted (by simp [empty]) fits cold)
      (Schedule.next (.link (term := entry) (by simp [install]) (by simp [install, empty])) .done)

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- Direct study of a standalone entry can strictly improve a fixed preparation
in the same repertoire. Its cold outline and decision keys determine its acquisition charge.
A successful original schedule supplies the capacity and task guarantee. -/
theorem strict_direct_study {prices : Weights} {law : Overlap.Law} {capacity : Nat}
    {repertoire : List (Term limits)} {steps : List (StudyStep limits)} {memory : Memory limits}
    {preparation : SkillCost} {entry : Term limits} {work peak : Nat}
    (schedule : Schedule prices capacity (· ∈ repertoire) empty steps memory preparation)
    (linked : memory.entry = some entry) (standalone : entry.Standalone)
    (cold : Derives prices empty (install empty entry) .study
      (Completed (install empty entry) entry) entry work peak)
    (solves : Solves representations prices law memory)
    (inhabited : Nonempty (Σ tag, (representations tag).ValidDisplay))
    (lessInvestment : work + installationIncrement prices empty entry + (prices.tick + prices.bind) < preparation.investment)
    (noHigherPeak : max peak (prices.slot + prices.focus) ≤ preparation.peak) :
    let directMemory : Memory limits := ⟨[entry], some entry⟩
    let directCharge : SkillCost :=
      ⟨work + installationIncrement prices empty entry + (prices.tick + prices.bind), max peak (prices.slot + prices.focus), 0, 0, 0⟩
    let directChecks := checks representations prices law directMemory directCharge
    let baselineChecks := checks representations prices law memory preparation
    Schedule prices capacity (· ∈ repertoire) empty [.acquire entry, .link entry] directMemory directCharge ∧
    Catalog.Feasible representations prices law capacity repertoire directChecks ∧
    Order.Includes (Order.Hull CheckLe baselineChecks) directChecks ∧
    ¬ Order.Includes (Order.Hull CheckLe directChecks) baselineChecks := by
  have acquired := schedule.entry_known (by simp [empty]) entry linked
  have permitted := schedule.permitted_procedures (by simp [empty]) entry acquired
  have included : [entry] ⊆ memory.procedures := by
    intro term known
    rw [List.mem_singleton.mp known]
    exact acquired
  have fits := (schedule.maintains_capacity (empty_fits capacity)).of_subset
    (smaller := install empty entry) included
  have directSchedule := Schedule.direct permitted fits cold
  have comparison := strict_schedule_pruning representations directSchedule schedule included
    linked.symm (by
      intro tag display selected selectedEntry
      have equal : entry = selected := Option.some.inj selectedEntry
      intro trace state ran
      exact (equal ▸ standalone).retainsAccess _ display.val ran)
    solves inhabited lessInvestment noHigherPeak
  exact ⟨directSchedule, comparison.1, comparison.2.2⟩

end Family

end Ink.Control.Study
