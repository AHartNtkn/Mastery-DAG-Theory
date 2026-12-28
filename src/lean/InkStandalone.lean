import InkControlPruning

/-! A term without calls or open recall keeps its execution access in any memory. -/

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
  | inferAt recollection rest =>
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
    {stack : List (Frame limits)} {recollection : Recollection limits} {rest : Term limits}
    (restStandalone : rest.Standalone) (held : ∀ frame ∈ stack, frame.Standalone) :
    (lookupResult memory recollection rest board stack).2.Standalone := by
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
