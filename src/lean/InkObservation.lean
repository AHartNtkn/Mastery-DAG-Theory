import InkExecution

/-! A finite replay depends on at most one board observation per physical tick. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits}

/-- A site's coordinates relative to the given origin. -/
def displacement (origin site : Site) : Site :=
  (site.1 - origin.1, site.2 - origin.2)

private theorem shift_displacement (origin site : Site) :
    shift origin (displacement origin site) = site := by
  apply Prod.ext <;> simp [shift, displacement] <;> omega

private theorem shift_commute (site first second : Site) :
    shift (shift site first) second = shift (shift site second) first := by
  apply Prod.ext <;> simp [shift] <;> omega

private theorem shift_injective (delta : Site) {first second : Site} :
    shift first delta = shift second delta ↔ first = second := by
  simp [shift, Prod.ext_iff]

private def agrees (delta : Site) (first second : Board limits) (sites : List Site) : Prop :=
  ∀ site ∈ sites, first.ink site = second.ink (shift site delta)

private def preserves (delta : Site) (first second updated replayed : Board limits) : Prop :=
  ∀ site, first.ink site = second.ink (shift site delta) →
    updated.ink site = replayed.ink (shift site delta)

/-- The square of cursor-relative sites within the given radius. -/
def InSquare (radius : Nat) (site : Site) : Prop :=
  -(radius : Int) ≤ site.1 ∧ site.1 ≤ (radius : Int) ∧
  -(radius : Int) ≤ site.2 ∧ site.2 ≤ (radius : Int)

private def Near (radius : Nat) (origin site : Site) : Prop :=
  InSquare radius (displacement origin site)

private theorem near_trans {first second third : Site} {a b : Nat}
    (firstNear : Near a first second) (secondNear : Near b second third) :
    Near (a + b) first third := by
  obtain ⟨_, _, _, _⟩ := firstNear
  obtain ⟨_, _, _, _⟩ := secondNear
  simp only [Near, InSquare, displacement] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

private def locations (board : Board limits) (offsets : List (Offset limits)) : List Site :=
  offsets.map (fun offset => shift board.pos offset.val)

private theorem coordinate_near (coordinate : Int) (radius : Nat)
    (bound : coordinate.natAbs ≤ radius) :
    -(radius : Int) ≤ coordinate ∧ coordinate ≤ (radius : Int) := by
  cases coordinate <;> constructor <;> simp_all [Int.natAbs] <;> omega

private theorem locations_near (board : Board limits) (offsets : List (Offset limits)) :
    ∀ site ∈ locations board offsets, Near limits.radius board.pos site := by
  intro site member
  obtain ⟨offset, _, rfl⟩ := List.mem_map.mp member
  obtain ⟨x, y⟩ := offset.property
  obtain ⟨left, right⟩ := coordinate_near _ _ x
  obtain ⟨bottom, top⟩ := coordinate_near _ _ y
  simp only [Near, InSquare, displacement, shift]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem agrees_sample {delta : Site} {first second : Board limits}
    (position : second.pos = shift first.pos delta) {offsets : List (Offset limits)}
    (agreement : agrees delta first second (locations first offsets))
    {offset : Offset limits} (present : offset ∈ offsets) :
    sample first offset = sample second offset := by
  simpa [sample, position, shift_commute first.pos delta offset.val] using
    agreement _ (List.mem_map_of_mem present)

private theorem agrees_observe {delta : Site} {first second : Board limits}
    (position : second.pos = shift first.pos delta) {field : Field limits}
    (agreement : agrees delta first second (locations first field.sites)) :
    field.observe first = field.observe second := by
  apply Subtype.ext
  exact List.map_congr_left (fun _ present => agrees_sample position agreement present)

private theorem take_board (board : Board limits) (stack : List (Frame limits))
    (response : Consequence limits) : (State.take board stack response).board = board := by
  cases response <;> rfl

private theorem take_replace (first second : Board limits) (stack : List (Frame limits))
    (response : Consequence limits) :
    State.take second stack response = { State.take first stack response with board := second } := by
  cases response <;> rfl

private def replayedState (delta : Site) (start other : Board limits)
    (state replayed : State limits) : Prop :=
  replayed.board.pos = shift state.board.pos delta ∧
  replayed.current = state.current ∧ replayed.stack = state.stack ∧
  preserves delta start other state.board replayed.board

private theorem replayedState.take {delta : Site} {first second : Board limits}
    (position : second.pos = shift first.pos delta) (stack : List (Frame limits))
    (selected : Consequence limits) :
    replayedState delta first second (State.take first stack selected) (State.take second stack selected) := by
  rw [take_replace first second]
  simpa [replayedState, take_board, preserves] using position

private theorem agrees_deposit {delta : Site} {first second : Board limits}
    (position : second.pos = shift first.pos delta) (stack : List (Frame limits))
    (target : Offset limits) (glyph : Glyph limits) (rest : Term limits) (ticks slots : Nat)
    (agreement : agrees delta first second (locations first [target])) :
    let original := finishDeposit first stack target glyph rest ticks slots
    let replayed := finishDeposit second stack target glyph rest ticks slots
    original.1 = replayed.1 ∧ replayedState delta first second original.2 replayed.2 := by
  have same := agrees_sample position agreement (List.mem_singleton_self target)
  have targetPosition : shift (shift first.pos delta) target.val = shift (shift first.pos target.val) delta := by
    rw [shift_commute]
  by_cases fresh : (sample first target).isNone = true
  · have freshOther := same ▸ fresh
    simp [finishDeposit, depositAt, guard, bind, Option.bind, pure, fresh, freshOther, position,
      replayedState, preserves]
    intro x y equal
    simp [targetPosition, shift_injective, equal]
  · have freshOther : ¬ (sample second target).isNone = true := same ▸ fresh
    simp [finishDeposit, depositAt, guard, bind, Option.bind, pure, failure, fresh, freshOther, position,
      replayedState, preserves]


private theorem deposit_support (board : Board limits) (stack : List (Frame limits))
    (target : Offset limits) (glyph : Glyph limits) (rest : Term limits) (ticks slots : Nat)
    (live : (finishDeposit board stack target glyph rest ticks slots).2.current ≠ .stuck) :
    ticks + 2 = (finishDeposit board stack target glyph rest ticks slots).1.ticks ∧
      ∀ site, site ∉ locations board [target] →
        (finishDeposit board stack target glyph rest ticks slots).2.board.ink site = board.ink site := by
  unfold finishDeposit at live ⊢
  split
  · rename_i updated written
    refine ⟨rfl, ?_⟩
    intro site outside
    unfold depositAt at written
    cases fresh : (sample board target).isNone <;>
      simp [fresh, guard, bind, Option.bind, pure] at written
    subst updated
    simp [locations] at outside
    simp [outside]
  · rename_i missing
    exact (live (by simp [missing])).elim

private theorem mapM_agrees {α β : Type} (sites : List α) (first second : α → Option β)
    (equal : ∀ site ∈ sites, first site = second site) :
    sites.mapM first = sites.mapM second := by
  induction sites with
  | nil => rfl
  | cons site tail ih =>
    simp only [List.mapM_cons, equal site (List.mem_cons_self ..)]
    rw [ih (fun next present => equal next (List.mem_cons_of_mem _ present))]

private theorem replay_lookup (memory : Memory limits) (recollection : Recollection limits) (rest : Term limits)
    (board : Board limits) (stack : List (Frame limits))
    (live : (lookupResult memory recollection rest board stack).2.current ≠ .stuck) :
    ∃ sites, (∀ site ∈ sites, Near limits.radius board.pos site) ∧
      sites.length + 1 ≤ (lookupResult memory recollection rest board stack).1.ticks ∧
      (∀ site, site ∉ sites → (lookupResult memory recollection rest board stack).2.board.ink site = board.ink site) ∧
      ∀ (delta : Site) (other : Board limits), other.pos = shift board.pos delta →
      agrees delta board other sites →
      (lookupResult memory recollection rest board stack).1 = (lookupResult memory recollection rest other stack).1 ∧
      replayedState delta board other
        (lookupResult memory recollection rest board stack).2 (lookupResult memory recollection rest other stack).2 := by
  classical
  have resolved : ∃ glyph, lookupResponse recollection rest board = .deposit recollection.target glyph rest := by
    cases result : (recollection.inputs.mapM (sample board)).bind (answer recollection) with
    | some glyph => exact ⟨glyph, by simp [lookupResponse, result]⟩
    | none => exact (live (by simp [lookupResult, lookupResponse, result, State.take])).elim
  obtain ⟨glyph, resolved⟩ := resolved
  let offsets := recollection.inputs ++ [recollection.target]
  have inputs (offset : Offset limits) (present : offset ∈ recollection.inputs) : offset ∈ offsets :=
    List.mem_append_left _ present
  have paid := deposit_support board stack recollection.target glyph rest recollection.inputs.length recollection.inputs.length
    (by simpa [lookupResult, resolved] using live)
  refine ⟨locations board offsets, locations_near board _, ?_, ?_, ?_⟩
  · simp only [locations, List.length_map, offsets, List.length_append, List.length_singleton,
      lookupResult, resolved]
    split <;> simpa [readMoment] using (Nat.le_of_eq paid.1)
  · intro site outside
    simp only [lookupResult, resolved]
    apply paid.2 site
    intro present
    apply outside
    simpa only [offsets, locations, List.map_append] using
      List.mem_append_right (locations board recollection.inputs) present
  · intro delta other position agreement
    have samples : ∀ offset ∈ recollection.inputs, sample board offset = sample other offset :=
      fun offset present => agrees_sample position agreement (inputs offset present)
    have operands : operandFacts recollection board = operandFacts recollection other :=
      List.map_congr_left (fun offset present => by rw [samples offset present])
    have response : lookupResponse recollection rest board = lookupResponse recollection rest other := by
      unfold lookupResponse
      rw [mapM_agrees _ _ _ samples]
    simp only [lookupResult, ← response, ← operands, resolved]
    have targetAgreement : agrees delta board other (locations board [recollection.target]) :=
      fun site present => agreement site (by
        simpa only [offsets, locations, List.map_append] using
          List.mem_append_right (locations board recollection.inputs) present)
    obtain ⟨interval, related⟩ := agrees_deposit position stack recollection.target glyph rest
      recollection.inputs.length recollection.inputs.length targetAgreement
    simp [interval, related]

private theorem replay_recall (memory : Memory limits) (field : Field limits) (board : Board limits)
    (stack : List (Frame limits)) (selected : Consequence limits)
    (live : (recallResult memory field board stack selected).2.current ≠ .stuck) :
    ∃ sites, (∀ site ∈ sites, Near limits.radius board.pos site) ∧
      sites.length + 1 ≤ (recallResult memory field board stack selected).1.ticks ∧
      (∀ site, site ∉ sites → (recallResult memory field board stack selected).2.board.ink site = board.ink site) ∧
      ∀ (delta : Site) (other : Board limits), other.pos = shift board.pos delta →
      agrees delta board other sites →
      field.observe board = field.observe other ∧
      (recallResult memory field board stack selected).1 = (recallResult memory field other stack selected).1 ∧
      replayedState delta board other
        (recallResult memory field board stack selected).2 (recallResult memory field other stack selected).2 := by
  classical
  cases selected with
  | deposit target glyph rest =>
    have paid := deposit_support board stack target glyph rest field.sites.length field.sites.length
      (by simpa [recallResult] using live)
    refine ⟨locations board (field.sites ++ [target]), locations_near board _, ?_, ?_, ?_⟩
    · simpa [locations, recallResult, readMoment] using (Nat.le_of_eq paid.1)
    · intro site outside
      apply paid.2 site
      intro present
      apply outside
      simpa only [locations, List.map_append] using
        List.mem_append_right (locations board field.sites) present
    · intro delta other position agreement
      simp only [locations, List.map_append] at agreement
      have observed : field.observe board = field.observe other :=
        agrees_observe position (fun site present => agreement site (List.mem_append_left _ present))
      obtain ⟨interval, related⟩ := agrees_deposit position stack target glyph rest
        field.sites.length field.sites.length (fun site present => agreement site (List.mem_append_right _ present))
      exact ⟨observed, by simp only [recallResult, observed, interval], related⟩
  | _ =>
    exact ⟨locations board field.sites, locations_near board _, by simp [locations, recallResult, readMoment, physical],
      fun _ _ => rfl, fun delta other position agreement => by
        have observed := agrees_observe position agreement
        exact ⟨observed, by simp only [recallResult, observed], replayedState.take position _ _⟩⟩


private theorem Step.replay {memory : Memory limits} {state next : State limits} {interval : Interval}
    (stepped : Step memory state interval next) (live : next.current ≠ .stuck) :
    ∃ sites : List Site, (∀ site ∈ sites, Near limits.radius state.board.pos site) ∧
      sites.length + 1 ≤ interval.ticks ∧
      (∀ site, site ∉ sites → next.board.ink site = state.board.ink site) ∧
      ∀ (delta : Site) (other : Board limits), other.pos = shift state.board.pos delta →
        agrees delta state.board other sites →
        ∃ replayed, Step memory { state with board := other } interval replayed ∧
          replayedState delta state.board other next replayed := by
  cases stepped with
  | move board stack offset rest =>
    refine ⟨[], by simp, by simp [physical, walk], fun _ _ => rfl, fun delta other position _ => ⟨_, Step.move other stack offset rest, ?_⟩⟩
    simpa [replayedState, preserves, position] using shift_commute board.pos delta offset.val
  | decline board stack =>
    exact ⟨[], by simp, by simp [physical], fun _ _ => rfl, fun _ other position _ =>
      ⟨_, Step.decline other stack, position, rfl, rfl, fun _ equal => equal⟩⟩
  | call board stack target yes no learned =>
    exact ⟨[], by simp, by simp [physical], fun _ _ => rfl, fun _ other position _ =>
      ⟨_, Step.call other stack target yes no learned, position, rfl, rfl, fun _ equal => equal⟩⟩
  | resumeCall board stack yes no accepted =>
    exact ⟨[], by simp, by simp [physical], fun _ _ => rfl, fun _ other position _ =>
      ⟨_, Step.resumeCall other stack yes no accepted, position, rfl, rfl, fun _ equal => equal⟩⟩
  | resumeSweep board stack sensor body rest accepted =>
    exact ⟨[], by simp, by simp [physical], fun _ _ => rfl, fun _ other position _ =>
      ⟨_, Step.resumeSweep other stack sensor body rest accepted, position, rfl, rfl, fun _ equal => equal⟩⟩
  | lookup board stack recollection rest =>
    obtain ⟨sites, near, budget, unchanged, supported⟩ := replay_lookup memory recollection rest board stack live
    refine ⟨sites, near, budget, unchanged, fun delta other position agreement => ?_⟩
    obtain ⟨interval, related⟩ := supported delta other position agreement
    exact ⟨_, interval.symm ▸ Step.lookup other stack recollection rest, related⟩
  | deposit board stack target glyph rest =>
    have paid := deposit_support board stack target glyph rest 0 0 live
    refine ⟨locations board [target], locations_near board _, by simpa [locations] using (Nat.le_of_eq paid.1), paid.2,
      fun _ other position agreement => ?_⟩
    obtain ⟨interval, related⟩ := agrees_deposit position stack target glyph rest 0 0 agreement
    exact ⟨_, interval.symm ▸ Step.deposit other stack target glyph rest, related⟩
  | branch board stack field cases arms =>
    refine ⟨locations board field.sites, locations_near board _, by simp [locations, readMoment, physical],
      fun _ _ => by rw [take_board], fun _ other position agreement => ?_⟩
    have observed : field.observe board = field.observe other := agrees_observe position agreement
    have response : branchResponse field cases arms board = branchResponse field cases arms other := by
      unfold branchResponse
      simp only [observed]
    refine ⟨State.take other stack (branchResponse field cases arms board), ?_, ?_⟩
    · simpa only [← observed, ← response] using Step.branch (memory := memory) other stack field cases arms
    · simpa only [← response] using replayedState.take position stack (branchResponse field cases arms board)
  | occupied board stack offset rest =>
    let field := sensorField (Sensor.occupied offset)
    refine ⟨locations board field.sites, locations_near board _, by simp [locations, field, sensorField, readMoment, physical],
      fun _ _ => by rw [take_board], fun _ other position agreement => ?_⟩
    have observed : field.observe board = field.observe other := agrees_observe position agreement
    have response : occupiedResponse offset rest board = occupiedResponse offset rest other := by
      unfold occupiedResponse
      rw [agrees_sample position agreement (by simp [field, sensorField, sensorOffset])]
    refine ⟨State.take other stack (occupiedResponse offset rest board), ?_, ?_⟩
    · dsimp only [field] at observed
      simpa only [← observed, ← response] using Step.occupied (memory := memory) other stack offset rest
    · simpa only [← response] using replayedState.take position stack (occupiedResponse offset rest board)
  | sweep board stack sensor body rest =>
    refine ⟨locations board (sensorField sensor).sites, locations_near board _, by simp [locations, sensorField, readMoment, physical],
      fun _ _ => by rw [take_board], fun _ other position agreement => ?_⟩
    have observed : (sensorField sensor).observe board = (sensorField sensor).observe other :=
      agrees_observe position agreement
    have response : sweepResponse sensor body rest board = sweepResponse sensor body rest other := by
      unfold sweepResponse
      rw [agrees_sample position agreement (by simp [sensorField])]
    refine ⟨State.take other stack (sweepResponse sensor body rest board), ?_, ?_⟩
    · simpa only [← observed, ← response] using Step.sweep (memory := memory) other stack sensor body rest
    · simpa only [← response] using replayedState.take position stack (sweepResponse sensor body rest board)
  | «recall» board stack field selected available =>
    obtain ⟨sites, near, budget, unchanged, supported⟩ := replay_recall memory field board stack selected live
    refine ⟨sites, near, budget, unchanged, fun delta other position agreement => ?_⟩
    obtain ⟨observed, interval, related⟩ := supported delta other position agreement
    have stillAvailable : memory.OpenCases field other selected := by
      simpa only [Memory.OpenCases, ← observed] using available
    exact ⟨_, interval.symm ▸ Step.recall other stack field selected stillAvailable, related⟩
  | recallMiss board stack field missing => exact (live rfl).elim

private theorem Run.not_stuck {memory : Memory limits} {state output : State limits} {trace : Trace}
    (ran : Run memory state trace output) (live : output.current ≠ .stuck) :
    state.current ≠ .stuck := by
  cases ran with
  | refl => exact live
  | step head _ => cases head <;> simp

private theorem finishDeposit_pos (board : Board limits) (stack : List (Frame limits))
    (target : Offset limits) (glyph : Glyph limits) (rest : Term limits)
    (ticks slots : Nat) :
    (finishDeposit board stack target glyph rest ticks slots).2.board.pos = board.pos := by
  unfold finishDeposit depositAt
  by_cases fresh : (sample board target).isNone = true <;>
    simp [fresh, guard, bind, Option.bind, pure, failure]

private theorem lookupResult_pos (memory : Memory limits) (board : Board limits)
    (stack : List (Frame limits)) (recollection : Recollection limits) (rest : Term limits) :
    (lookupResult memory recollection rest board stack).2.board.pos = board.pos := by
  unfold lookupResult
  cases lookupResponse recollection rest board <;> simp [take_board, finishDeposit_pos]

private theorem recallResult_pos (memory : Memory limits) (board : Board limits)
    (stack : List (Frame limits)) (field : Field limits) (selected : Consequence limits) :
    (recallResult memory field board stack selected).2.board.pos = board.pos := by
  cases selected <;> simp [recallResult, take_board, finishDeposit_pos]

private theorem step_near {memory : Memory limits} {state next : State limits} {interval : Interval}
    (step : Step memory state interval next) :
    Near interval.ticks state.board.pos next.board.pos := by
  cases step
  case move board stack offset rest =>
    have unit := offset.property
    obtain ⟨left, right⟩ := coordinate_near offset.val.1 1 (by omega)
    obtain ⟨bottom, top⟩ := coordinate_near offset.val.2 1 (by omega)
    simp [Near, InSquare, displacement, shift, physical, walk] <;>
      exact ⟨by omega, by omega, by omega, by omega⟩
  all_goals simp [Near, InSquare, displacement, lookupResult_pos, recallResult_pos, finishDeposit_pos, take_board]

/-- An actual path whose every cursor position lies within a square around
a fixed origin. The transition rules are the ordinary Ink steps. -/
inductive ConfinedRun (memory : Memory limits) (origin : Site) (radius : Nat) :
    State limits → Trace → State limits → Prop where
  | refl (state) (inside : InSquare radius (displacement origin state.board.pos)) :
      ConfinedRun memory origin radius state [] state
  | step {state next output interval tail}
      (inside : InSquare radius (displacement origin state.board.pos))
      (head : Step memory state interval next)
      (remaining : ConfinedRun memory origin radius next tail output) :
      ConfinedRun memory origin radius state (interval :: tail) output

/-- A confined path is an ordinary Ink execution. -/
theorem ConfinedRun.run {memory : Memory limits} {origin : Site} {radius : Nat}
    {state output : State limits} {trace : Trace}
    (ran : ConfinedRun memory origin radius state trace output) : Run memory state trace output := by
  induction ran with
  | refl => exact .refl _
  | step _ head _ ih => exact .step head ih

private theorem ConfinedRun.recenter {memory : Memory limits} {old new : Site} {a b : Nat}
    {state output : State limits} {trace : Trace}
    (ran : ConfinedRun memory old b state trace output) (center : Near a new old) :
    ConfinedRun memory new (a + b) state trace output := by
  induction ran with
  | refl state inside => exact .refl state (near_trans center inside)
  | step inside head _ ih => exact .step (near_trans center inside) head ih

private theorem Run.confined_ticks {memory : Memory limits} {state output : State limits} {trace : Trace}
    (ran : Run memory state trace output) :
    ConfinedRun memory state.board.pos (trace.map Interval.ticks).sum state trace output := by
  induction ran with
  | refl state => exact .refl state (by simp [InSquare, displacement])
  | step head _ ih =>
    exact .step (by simp [InSquare, displacement] <;> omega) head (ih.recenter (step_near head))

private theorem ConfinedRun.final_near {memory : Memory limits} {origin : Site} {radius : Nat}
    {state output : State limits} {trace : Trace}
    (ran : ConfinedRun memory origin radius state trace output) : Near radius origin output.board.pos := by
  induction ran with
  | refl _ inside => exact inside
  | step _ _ _ ih => exact ih

private theorem ConfinedRun.replay {memory : Memory limits} {origin : Site} {radius : Nat}
    {state output : State limits} {trace : Trace}
    (ran : ConfinedRun memory origin radius state trace output) (live : output.current ≠ .stuck) :
    ∃ sites : List Site,
      (∀ site ∈ sites, Near (radius + limits.radius) origin site) ∧
      sites.length + trace.length ≤ (trace.map Interval.ticks).sum ∧
      (∀ site, site ∉ sites → output.board.ink site = state.board.ink site) ∧
      ∀ (delta : Site) (other : Board limits), other.pos = shift state.board.pos delta →
        agrees delta state.board other sites →
        ∃ replayed, Run memory { state with board := other } trace replayed ∧
          replayedState delta state.board other output replayed := by
  induction ran with
  | refl state _ =>
    exact ⟨[], by simp, by simp, fun _ _ => rfl, fun _ other position _ =>
      ⟨_, Run.refl _, position, rfl, rfl, fun _ equal => equal⟩⟩
  | @step state next output interval tail inside head remaining ih =>
    obtain ⟨firstSites, firstNear, firstBudget, firstUnchanged, firstReplay⟩ :=
      head.replay (remaining.run.not_stuck live)
    obtain ⟨restSites, restNear, restBudget, restUnchanged, restReplay⟩ := ih live
    refine ⟨firstSites ++ restSites, ?_, ?_, ?_, ?_⟩
    · intro site member
      rcases List.mem_append.mp member with front | tail
      · exact near_trans inside (firstNear site front)
      · exact restNear site tail
    · simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      omega
    · intro site outside
      rw [restUnchanged site (fun present => outside (List.mem_append_right _ present)),
        firstUnchanged site (fun present => outside (List.mem_append_left _ present))]
    intro delta other position agreement
    obtain ⟨middle, headReplay, moved, current, stack, ink⟩ := firstReplay delta other position
      (fun site present => agreement site (List.mem_append_left _ present))
    obtain ⟨replayed, tailReplay, finalPosition, finalCurrent, finalStack, finalInk⟩ :=
      restReplay delta middle.board moved
        (fun site present => ink site (agreement site (List.mem_append_right _ present)))
    have middleState : middle = { next with board := middle.board } := by
      cases middle
      simp_all
    refine ⟨replayed, .step headReplay (middleState.symm ▸ tailReplay),
      finalPosition, finalCurrent, finalStack, fun site equal => finalInk site (ink site equal)⟩


/-- A submission takes its standing entry along an actual path confined to
the given radius around its entry cursor. -/
def ConfinedSubmission (memory : Memory limits) (input : Board limits) (trace : Trace)
    (output : Board limits) (radius : Nat) : Prop :=
  ∃ entry ∈ memory.procedures, memory.entry = some entry ∧
    ConfinedRun memory input.pos radius (State.start entry input) trace (State.returned output true)

theorem Submitted.confined_ticks {memory : Memory limits} {input output : Board limits} {trace : Trace}
    (submitted : Submitted memory input trace output) :
    ConfinedSubmission memory input trace output (trace.map Interval.ticks).sum := by
  obtain ⟨entry, learned, standing, ran⟩ := submitted
  exact ⟨entry, learned, standing, ran.confined_ticks⟩

/-- Any physical tick limit also bounds every prefix cursor displacement. -/
theorem Submitted.confined_of_ticks_le {memory : Memory limits} {input output : Board limits}
    {trace : Trace} {radius : Nat} (submitted : Submitted memory input trace output)
    (bound : (trace.map Interval.ticks).sum ≤ radius) :
    ConfinedSubmission memory input trace output radius := by
  obtain ⟨entry, learned, standing, ran⟩ := submitted.confined_ticks
  have center : Near (radius - (trace.map Interval.ticks).sum) input.pos input.pos := by
    simp [Near, InSquare, displacement] <;> omega
  have positionBound := ran.recenter center
  have width : radius - (trace.map Interval.ticks).sum + (trace.map Interval.ticks).sum = radius := by
    omega
  exact ⟨entry, learned, standing, width ▸ positionBound⟩

/-- A local output offset at the final cursor remains in the expanded entry square. -/
theorem ConfinedSubmission.read_site {memory : Memory limits} {input output : Board limits}
    {trace : Trace} {radius : Nat} (submitted : ConfinedSubmission memory input trace output radius)
    (offset : Offset limits) :
    ∃ site, InSquare (radius + limits.radius) site ∧ shift output.pos offset.val = shift input.pos site := by
  obtain ⟨entry, learned, standing, ran⟩ := submitted
  let site := shift output.pos offset.val
  have nearFinal : Near radius input.pos output.pos := ran.final_near
  have nearOffset : Near limits.radius output.pos site :=
    locations_near output [offset] site (by simp [locations, site])
  exact ⟨displacement input.pos site, near_trans nearFinal nearOffset, (shift_displacement _ _).symm⟩

/-- Agreement on a list of sites relative to the starting cursor suffices to replay a submission
with the same intervals and final displacement. Each interval reserves one tick in addition to
the sites it observes. Every changed site occurs in the list, and replay preserves final agreement
at every initially agreeing site. -/
theorem ConfinedSubmission.replay_square {memory : Memory limits} {input output : Board limits} {trace : Trace} {radius : Nat}
    (submitted : ConfinedSubmission memory input trace output radius) :
    ∃ sites : List Site,
      (∀ site ∈ sites, InSquare (radius + limits.radius) site) ∧
      sites.length + trace.length ≤ (trace.map Interval.ticks).sum ∧
      (∀ site, site ∉ sites →
        output.ink (shift input.pos site) = input.ink (shift input.pos site)) ∧
      ∀ other : Board limits,
        (∀ site ∈ sites, input.ink (shift input.pos site) = other.ink (shift other.pos site)) →
        ∃ replayed, Submitted memory other trace replayed ∧
          (∀ site, output.pos = shift input.pos site → replayed.pos = shift other.pos site) ∧
          (∀ site, input.ink (shift input.pos site) = other.ink (shift other.pos site) →
            output.ink (shift input.pos site) = replayed.ink (shift other.pos site)) := by
  obtain ⟨entry, learned, standing, ran⟩ := submitted
  obtain ⟨sites, near, budget, unchanged, replay⟩ := ran.replay (by simp [State.returned])
  refine ⟨sites.map (displacement input.pos), ?_, by simpa using budget, ?_, ?_⟩
  · intro site member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact near original present
  · intro site outside
    apply unchanged
    intro present
    apply outside
    have member := List.mem_map_of_mem (f := displacement input.pos) present
    have equal : displacement input.pos (shift input.pos site) = site := by
      apply Prod.ext <;> simp [shift, displacement] <;> omega
    simpa only [equal] using member
  intro other agreement
  let delta := displacement input.pos other.pos
  have position : shift input.pos delta = other.pos := shift_displacement _ _
  have translate (site : Site) : shift (shift input.pos site) delta = shift other.pos site := by
    rw [shift_commute, position]
  have support : agrees delta input other sites := by
    intro site present
    have equal := agreement _ (List.mem_map_of_mem (f := displacement input.pos) present)
    rw [← translate, shift_displacement] at equal
    exact equal
  obtain ⟨replayed, replayRan, moved, current, stack, ink⟩ := replay delta other position.symm support
  have returned : replayed = State.returned replayed.board true := by
    cases replayed
    simp_all [State.returned]
  refine ⟨replayed.board, ⟨entry, learned, standing, returned ▸ replayRan⟩, ?_, ?_⟩
  · intro site finish
    calc
      replayed.board.pos = shift output.pos delta := moved
      _ = shift (shift input.pos site) delta := by rw [finish]
      _ = shift other.pos site := translate site
  · intro site equal
    rw [← translate] at equal ⊢
    exact ink _ equal

/-- A confined submission is a submission of the same standing entry. -/
theorem ConfinedSubmission.submitted {memory : Memory limits} {input output : Board limits}
    {trace : Trace} {radius : Nat} (confined : ConfinedSubmission memory input trace output radius) :
    Submitted memory input trace output := by
  obtain ⟨entry, known, standing, ran⟩ := confined
  exact ⟨entry, known, standing, ran.run⟩

/-- Agreement in the expanded entry square replays the submission and
preserves a local answer at the same offset from its final cursor. -/
theorem ConfinedSubmission.replay_final_read {memory : Memory limits} {input output other : Board limits}
    {trace : Trace} {radius : Nat} (original : ConfinedSubmission memory input trace output radius)
    (offset : Offset limits)
    (agreement : ∀ site, InSquare (radius + limits.radius) site →
      input.ink (shift input.pos site) = other.ink (shift other.pos site)) :
    ∃ replayed, Submitted memory other trace replayed ∧
      output.ink (shift output.pos offset.val) = replayed.ink (shift replayed.pos offset.val) := by
  obtain ⟨sites, localSupport, _, _, replay⟩ := original.replay_square
  obtain ⟨replayed, ran, exit, sameInk⟩ :=
    replay other (fun site member => agreement site (localSupport site member))
  obtain ⟨site, localRead, originalRead⟩ := original.read_site offset
  have position := exit (displacement input.pos output.pos) (shift_displacement _ _).symm
  have replayedRead : shift replayed.pos offset.val = shift other.pos site := by
    rw [position]
    have x := congrArg Prod.fst originalRead
    have y := congrArg Prod.snd originalRead
    simp only [shift] at x y ⊢
    apply Prod.ext <;> simp [displacement] <;> omega
  exact ⟨replayed, ran, by rw [originalRead, replayedRead]; exact sameInk site (agreement site localRead)⟩

/-- Physical ticks bound the displacement of every cursor prefix. -/
theorem Submitted.replay_square {memory : Memory limits} {input output : Board limits} {trace : Trace}
    (submitted : Submitted memory input trace output) :
    ∃ sites : List Site,
      (∀ site ∈ sites, InSquare ((trace.map Interval.ticks).sum + limits.radius) site) ∧
      sites.length + trace.length ≤ (trace.map Interval.ticks).sum ∧
      (∀ site, site ∉ sites →
        output.ink (shift input.pos site) = input.ink (shift input.pos site)) ∧
      ∀ other : Board limits,
        (∀ site ∈ sites, input.ink (shift input.pos site) = other.ink (shift other.pos site)) →
        ∃ replayed, Submitted memory other trace replayed ∧
          (∀ site, output.pos = shift input.pos site → replayed.pos = shift other.pos site) ∧
          (∀ site, input.ink (shift input.pos site) = other.ink (shift other.pos site) →
            output.ink (shift input.pos site) = replayed.ink (shift other.pos site)) :=
  submitted.confined_ticks.replay_square

/-- The replay footprint also preserves the original tick-count bound. -/
theorem Submitted.replay_budget {memory : Memory limits} {input output : Board limits} {trace : Trace}
    (submitted : Submitted memory input trace output) :
    ∃ sites : List Site, sites.length + trace.length ≤ (trace.map Interval.ticks).sum ∧
      (∀ site, site ∉ sites →
        output.ink (shift input.pos site) = input.ink (shift input.pos site)) ∧
      ∀ other : Board limits,
        (∀ site ∈ sites, input.ink (shift input.pos site) = other.ink (shift other.pos site)) →
        ∃ replayed, Submitted memory other trace replayed ∧
          (∀ site, output.pos = shift input.pos site → replayed.pos = shift other.pos site) ∧
          (∀ site, input.ink (shift input.pos site) = other.ink (shift other.pos site) →
            output.ink (shift input.pos site) = replayed.ink (shift other.pos site)) := by
  obtain ⟨sites, _, budget, unchanged, replay⟩ := submitted.replay_square
  exact ⟨sites, budget, unchanged, replay⟩

/-- Agreement on a list of sites relative to the starting cursor suffices to replay a submission
with the same intervals and final displacement. The list length is bounded by the physical ticks.
The replay preserves final agreement at every initially agreeing site, including outside the list. -/
theorem Submitted.replay {memory : Memory limits} {input output : Board limits} {trace : Trace}
    (submitted : Submitted memory input trace output) :
    ∃ sites : List Site, sites.length ≤ (trace.map Interval.ticks).sum ∧
      ∀ other : Board limits,
        (∀ site ∈ sites, input.ink (shift input.pos site) = other.ink (shift other.pos site)) →
        ∃ replayed, Submitted memory other trace replayed ∧
          (∀ site, output.pos = shift input.pos site → replayed.pos = shift other.pos site) ∧
          (∀ site, input.ink (shift input.pos site) = other.ink (shift other.pos site) →
            output.ink (shift input.pos site) = replayed.ink (shift other.pos site)) := by
  obtain ⟨sites, budget, _, replay⟩ := submitted.replay_budget
  exact ⟨sites, by omega, replay⟩

end Ink.Control
