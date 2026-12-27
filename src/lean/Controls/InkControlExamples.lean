import InkControlPruning
import InkDAG

/-! Red and blue controls for learned alternatives and directed entry. -/

set_option autoImplicit false

namespace Ink.Control.Examples

open SkillModel Contracts Study

private def limits : Limits := ⟨2, 1, 2, 2⟩
private def origin : Offset limits := ⟨(0, 0), by decide⟩
private def red : Glyph limits := ⟨0, by decide⟩
private def blue : Glyph limits := ⟨1, by decide⟩
private def redTest : Sensor limits := .isGlyph origin red
private def blueTest : Sensor limits := .isGlyph origin blue
private def field : Field limits := sensorField redTest
private def redBoard : Board limits := ⟨fun site => if site = (0, 0) then some red else none, (0, 0)⟩
private def succeeds : Term limits := .require redTest .stop
private def declinesOnBlue : Term limits := .require blueTest .decline
private def declinesOnRed : Term limits := .require redTest .decline
private def openEntry : Term limits := .recall field
private def unambiguous : Memory limits := ⟨[openEntry, succeeds, declinesOnBlue], some openEntry⟩
private def ambiguous : Memory limits := install unambiguous declinesOnRed
private def directed : Memory limits := { ambiguous with entry := some succeeds }

private def redFact : Fact limits := (origin, some red)
private def blueFact : Fact limits := (origin, some blue)
private def success : Consequence limits := .reply true
private def decline : Consequence limits := .enter .decline

private def oneGlyphLimits : Limits := ⟨1, 1, 2, 2⟩
private def oneGlyphOrigin : Offset oneGlyphLimits := ⟨(0, 0), by decide⟩
private def onlyGlyph : Glyph oneGlyphLimits := ⟨0, by decide⟩
private def oneGlyphBoard : Board oneGlyphLimits :=
  ⟨fun site => if site = (0, 0) then some onlyGlyph else none, (0, 0)⟩
private def blueBoard : Board limits :=
  ⟨fun site => if site = (0, 0) then some blue else none, (0, 0)⟩

/-- The red match still names red when blue is available. Occupancy also accepts blue. -/
theorem occupancy_and_literal_match_under_alphabet_extension :
    occupiedResponse oneGlyphOrigin .stop oneGlyphBoard = .reply true ∧
    branchResponse (sensorField (.isGlyph oneGlyphOrigin onlyGlyph))
      (glyphCases oneGlyphOrigin onlyGlyph) (fun _ => .stop) oneGlyphBoard = .reply true ∧
    occupiedResponse origin .stop blueBoard = .reply true ∧
    branchResponse field (glyphCases origin red) (fun _ => .stop) blueBoard = .reply false :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem red_ne_blue : redFact ≠ blueFact := by decide
private theorem decline_ne_success : decline ≠ success := by simp [decline, success]

private theorem red_observation : (field.observe redBoard).facts = [redFact] := rfl

private theorem red_case : casesAt succeeds = [([redFact], success)] := rfl
private theorem blue_case : casesAt declinesOnBlue = [([blueFact], decline)] := rfl
private theorem competing_case : casesAt declinesOnRed = [([redFact], decline)] := rfl

private theorem red_memory : unambiguous.associations = [([redFact], success), ([blueFact], decline)] := rfl
private theorem red_memory_extended :
    ambiguous.associations = [([redFact], decline), ([redFact], success), ([blueFact], decline)] := rfl

private theorem share_singleton {fact : Fact limits} : Overlap.Shares [fact] [redFact] ↔ fact = redFact := by
  simp [Overlap.Shares, eq_comm]

open Classical in
/-- A learned blue decline has no overlap on red, while adding a red decline contributes both rival counts. -/
theorem red_profiles :
    responseProfile unambiguous (field.observe redBoard).facts success = ⟨[], []⟩ ∧
    responseProfile ambiguous (field.observe redBoard).facts success = ⟨[1], [1]⟩ := by
  have original :
      Overlap.mapResponses Consequence.responseKey unambiguous.associations = unambiguous.associations := rfl
  have extended :
      Overlap.mapResponses Consequence.responseKey ambiguous.associations = ambiguous.associations := rfl
  have sameSuccess : success.responseKey = success := rfl
  unfold responseProfile
  rw [original, extended, sameSuccess, red_observation, Overlap.profile_single_fact, Overlap.profile_single_fact]
  have compatibleOriginal : Overlap.compatibleResponses unambiguous.associations [redFact] success = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro response present
    obtain ⟨other, cue, learned, shared, _⟩ := Overlap.mem_compatibleResponses.mp present
    rw [red_memory] at learned
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at learned
    rcases learned with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact other rfl
    · exact red_ne_blue (share_singleton.mp shared).symm
  have individualOriginal : Overlap.factResponses unambiguous.associations redFact success = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro response present
    obtain ⟨other, cue, learned, supports⟩ := Overlap.mem_factResponses.mp present
    rw [red_memory] at learned
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at learned
    rcases learned with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact other rfl
    · exact red_ne_blue (List.mem_singleton.mp supports)
  have compatibleExtended : Overlap.compatibleResponses ambiguous.associations [redFact] success = [decline] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (Overlap.compatibleResponses_nodup _ _ _) (by simp)).mpr
    intro response
    simp only [Overlap.mem_compatibleResponses, red_memory_extended, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨other, cue, ⟨_, rfl⟩ | (⟨_, rfl⟩ | ⟨_, rfl⟩), _, _⟩
      · rfl
      · exact (other rfl).elim
      · rfl
    · rintro rfl
      exact ⟨decline_ne_success, [redFact], Or.inl ⟨rfl, rfl⟩,
        share_singleton.mpr rfl, by simp [Overlap.Compatible]⟩
  have individualExtended : Overlap.factResponses ambiguous.associations redFact success = [decline] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (Overlap.factResponses_nodup _ _ _) (by simp)).mpr
    intro response
    simp only [Overlap.mem_factResponses, red_memory_extended, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨other, cue, ⟨_, rfl⟩ | (⟨_, rfl⟩ | ⟨_, rfl⟩), _⟩
      · rfl
      · exact (other rfl).elim
      · rfl
    · rintro rfl
      exact ⟨decline_ne_success, [redFact], Or.inl ⟨rfl, rfl⟩, List.mem_cons_self⟩
  simp [compatibleOriginal, individualOriginal, compatibleExtended, individualExtended]

private theorem red_available : unambiguous.OpenCases field redBoard success := by
  refine ⟨succeeds, by simp [unambiguous], [redFact], ?_, ?_⟩
  · simp [red_case]
  · rw [red_observation]
    exact fun _ member => member

private theorem unambiguous_choice {selected : Consequence limits}
    (available : unambiguous.OpenCases field redBoard selected) : selected = success := by
  obtain ⟨term, learned, cue, response, fullyObserved⟩ := available
  change term ∈ [openEntry, succeeds, declinesOnBlue] at learned
  simp only [List.mem_cons, List.not_mem_nil, or_false] at learned
  rcases learned with rfl | rfl | rfl
  · cases response
  · exact (Prod.mk.inj (List.mem_singleton.mp (red_case ▸ response))).2
  · rw [blue_case] at response
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp response)
    have blueRead := fullyObserved (a := blueFact) List.mem_cons_self
    rw [red_observation, List.mem_singleton] at blueRead
    exact (red_ne_blue blueRead.symm).elim

private theorem competing_available {memory : Memory limits}
    (mastered : declinesOnRed ∈ memory.procedures) : memory.OpenCases field redBoard decline := by
  refine ⟨declinesOnRed, mastered, [redFact], ?_, ?_⟩
  · simp [competing_case]
  · rw [red_observation]
    exact fun _ member => member

private def prices : Weights := ⟨1, 1, 1, 1, by decide⟩
private def law : Overlap.Law := Overlap.additiveLaw 2 id (by decide) rfl (fun order => order)

private noncomputable def onlyRead : Interval := (recallResult unambiguous field redBoard [] success).1

private theorem onlyRead_price (calibration : Overlap.Law) :
    charge prices calibration [onlyRead] = ⟨2, 1, 0⟩ := by
  have profile := red_profiles.1
  change charge prices calibration
    [readMoment unambiguous (field.observe redBoard).facts success (physical (limits := limits) [] 2 1 0)] = _
  simp [charge, readMoment, physical, profile, prices, calibration.zero]

private theorem recall_step (interval : Interval) (next : State limits)
    (step : Step unambiguous (State.start openEntry redBoard) interval next) :
    interval = onlyRead ∧ next = State.returned redBoard true := by
  change Step unambiguous ⟨redBoard, .enter (.recall field), []⟩ interval next at step
  cases step with
  | «recall» =>
    rename_i selected available
    obtain rfl := unambiguous_choice available
    exact ⟨rfl, rfl⟩
  | recallMiss =>
    rename_i missing
    exact (missing success red_available).elim

private theorem no_step_at_reply {memory : Memory limits} {accepted : Bool} {board : Board limits}
    {interval : Interval} {next : State limits} : ¬ Step memory (State.returned board accepted) interval next := by
  intro step
  change Step memory ⟨board, .reply accepted, []⟩ interval next at step
  cases step

private theorem finished_run {memory : Memory limits} {board output : Board limits} {trace : Trace}
    (run : Run memory (State.returned board true) trace (State.returned output true)) :
    trace = [] ∧ output = board := by
  change Run memory ⟨board, .reply true, []⟩ trace ⟨output, .reply true, []⟩ at run
  cases run with
  | refl => exact ⟨rfl, rfl⟩
  | step head _ => exact (no_step_at_reply head).elim

/-- Automatic recall charges one unary read and guarantees a submission on the red board. -/
theorem successful_recall (calibration : Overlap.Law) : Guarantees prices calibration unambiguous redBoard
    (fun output effort => output = redBoard ∧ effort = ⟨2, 1, 0⟩) := by
  constructor
  · refine ⟨openEntry, by simp [unambiguous], rfl, ?_⟩
    apply Finishes.advance
    · exact ⟨onlyRead, State.returned redBoard true, Step.recall _ _ _ _ red_available⟩
    · intro interval next step
      obtain ⟨_, rfl⟩ := recall_step interval next step
      exact Finishes.submit redBoard
  · rintro trace output ⟨entry, _, standing, run⟩
    change some openEntry = some entry at standing
    obtain rfl := Option.some.inj standing
    change Run unambiguous ⟨redBoard, .enter (.recall field), []⟩ trace ⟨output, .reply true, []⟩ at run
    cases run with
    | step head remaining =>
      obtain ⟨rfl, next⟩ := recall_step _ _ head
      rw [next] at remaining
      obtain ⟨rfl, rfl⟩ := finished_run remaining
      exact ⟨rfl, onlyRead_price calibration⟩

private theorem false_reply_cannot_finish {memory : Memory limits} {board : Board limits}
    (finishes : Finishes memory (State.returned board false)) : False := by
  change Finishes memory ⟨board, .reply false, []⟩ at finishes
  cases finishes with
  | advance enabled _ =>
    obtain ⟨_, _, step⟩ := enabled
    exact no_step_at_reply step

private theorem rival_defeats_recall {memory : Memory limits}
    (mastered : declinesOnRed ∈ memory.procedures) :
    ¬ Finishes memory (State.start openEntry redBoard) := by
  intro finishes
  change Finishes memory ⟨redBoard, .enter (.recall field), []⟩ at finishes
  cases finishes with
  | advance _ all =>
    have afterRecall := all (Step.recall redBoard [] field decline (competing_available mastered))
    change Finishes memory ⟨redBoard, .enter .decline, []⟩ at afterRecall
    cases afterRecall with
    | advance _ next =>
      exact false_reply_cannot_finish (next (Step.decline redBoard []))

/-- A newly learned red alternative defeats automatic recall by allowing a terminating decline. -/
theorem new_alternative_defeats_recall (calibration : Overlap.Law) :
    ¬ Guarantees prices calibration ambiguous redBoard (fun _ _ => True) := by
  rintro ⟨⟨entry, _, standing, finishes⟩, _⟩
  change some openEntry = some entry at standing
  obtain rfl := Option.some.inj standing
  exact rival_defeats_recall List.mem_cons_self finishes

private theorem branch_response : branchResponse field (glyphCases origin red) (fun _ => .stop) redBoard = success := rfl

private noncomputable def directedRead : Interval :=
  readMoment directed (field.observe redBoard).facts success (physical (limits := limits) [] 2 1 0)

private theorem directed_step :
    Step directed (State.start succeeds redBoard) directedRead (State.returned redBoard true) := by
  have stepped := Step.branch (memory := directed) redBoard [] field (glyphCases origin red) (fun _ => .stop)
  rw [branch_response] at stepped
  exact stepped

private theorem directed_step_unique {interval : Interval} {next : State limits}
    (step : Step directed (State.start succeeds redBoard) interval next) :
    interval = directedRead ∧ next = State.returned redBoard true := by
  change Step directed ⟨redBoard, .enter (.branch field (glyphCases origin red) (fun _ => .stop)), []⟩ interval next at step
  cases step with
  | branch =>
    rw [branch_response]
    exact ⟨rfl, rfl⟩

private theorem directed_read_price (calibration : Overlap.Law) :
    charge prices calibration [directedRead] = ⟨2 + calibration.price ⟨[1], [1]⟩, 1, 0⟩ := by
  have overlap := red_profiles.2
  change charge prices calibration
    [readMoment directed (field.observe redBoard).facts success (physical (limits := limits) [] 2 1 0)] = _
  have same : directed.associations = ambiguous.associations := rfl
  have sameProfile :
      responseProfile directed (field.observe redBoard).facts success =
        responseProfile ambiguous (field.observe redBoard).facts success := by
    simp only [responseProfile, same]
  simp [charge, readMoment, physical, sameProfile, overlap, prices]

/-- Directed entry still succeeds with the red rival present and pays the corresponding surcharge. -/
theorem directed_entry_pays_for_red_rival (calibration : Overlap.Law) :
    Guarantees prices calibration directed redBoard
      (fun output effort => output = redBoard ∧ effort = ⟨2 + calibration.price ⟨[1], [1]⟩, 1, 0⟩) := by
  constructor
  · refine ⟨succeeds, by simp [directed, ambiguous, install, unambiguous], rfl, ?_⟩
    apply Finishes.advance
    · exact ⟨directedRead, State.returned redBoard true, directed_step⟩
    · intro _ _ step
      obtain ⟨_, rfl⟩ := directed_step_unique step
      exact Finishes.submit redBoard
  · rintro trace output ⟨entry, _, standing, run⟩
    change some succeeds = some entry at standing
    obtain rfl := Option.some.inj standing
    change Run directed ⟨redBoard, .enter (.branch field (glyphCases origin red) (fun _ => .stop)), []⟩
      trace ⟨output, .reply true, []⟩ at run
    cases run with
    | step head remaining =>
      obtain ⟨rfl, next⟩ := directed_step_unique head
      rw [next] at remaining
      obtain ⟨rfl, rfl⟩ := finished_run remaining
      exact ⟨rfl, directed_read_price calibration⟩

private noncomputable def capacity : Nat := ambiguous.addresses.length

private theorem enough_addresses : Fits capacity ambiguous := by
  classical
  let addressOf (address : {value // value ∈ ambiguous.addresses}) : Fin capacity :=
    ⟨ambiguous.addresses.idxOf address.val, List.idxOf_lt_length_of_mem address.property⟩
  refine ⟨addressOf, ?_⟩
  intro first second same
  apply Subtype.ext
  calc
    first.val = ambiguous.addresses.get (addressOf first) := (List.getElem_idxOf _).symm
    _ = ambiguous.addresses.get (addressOf second) := congrArg ambiguous.addresses.get same
    _ = second.val := List.getElem_idxOf _

private theorem require_outline {earlier resulting : Memory limits} {scope : Scope limits}
    (site : Offset limits) (glyph : Glyph limits) {rest : Term limits} {work peak : Nat}
    (arm : Derives prices earlier resulting .study
      (ArmScope scope (glyphCases site glyph) (fun _ => rest) rest) rest work peak) :
    Derives prices earlier resulting .study scope (.require (.isGlyph site glyph) rest)
      (2 + work) (max 2 peak) := by
  let sensor := Sensor.isGlyph site glyph
  have arms : distinctArms (glyphCases site glyph) (fun _ => rest) = [rest] := rfl
  have outline := Derives.branch (prices := prices) (earlier := earlier)
    (resulting := resulting) (mode := .study) (scope := scope)
    (arms := fun _ : {observed // observed ∈ (glyphCases site glyph).samples} => rest)
    (work := fun _ => work) (peak := fun _ => peak)
    ((Or.inr ⟨site, glyph, rest, rfl⟩) : BranchAllowed (sensorField sensor) (glyphCases site glyph) fun _ => rest)
    (by
      intro selected member
      rw [arms, List.mem_singleton] at member
      subst selected
      exact arm)
  change Derives prices earlier resulting .study scope (.require sensor rest) _ _ at outline
  rw [arms] at outline
  change Derives prices earlier resulting .study scope (.require sensor rest)
    (2 + (work + 0)) (max 2 (max peak 0)) at outline
  simpa using outline

private theorem succeeds_ne_blue : succeeds ≠ declinesOnBlue := by
  intro equal
  have same := congrArg casesAt equal
  simp [red_case, blue_case, red_ne_blue] at same

private theorem red_rival_fresh : declinesOnRed ∉ unambiguous.procedures := by
  intro learned
  simp only [unambiguous, List.mem_cons, List.not_mem_nil, or_false] at learned
  rcases learned with recallEqual | check | blue
  · cases recallEqual
  · have same := congrArg casesAt check
    simp [competing_case, red_case, decline_ne_success] at same
  · have same := congrArg casesAt blue
    simp [competing_case, blue_case, red_ne_blue] at same

private theorem recall_ne_check : openEntry ≠ succeeds := by
  intro equal
  cases equal

private theorem recall_ne_blue : openEntry ≠ declinesOnBlue := by
  intro equal
  cases equal

private theorem recall_ne_rival : openEntry ≠ declinesOnRed := by
  intro equal
  cases equal

private theorem check_ne_rival : succeeds ≠ declinesOnRed := by
  intro equal
  exact red_rival_fresh (by simp [unambiguous, ← equal])

private theorem unambiguous_nodup : unambiguous.procedures.Nodup := by
  simp [unambiguous, recall_ne_check, recall_ne_blue, succeeds_ne_blue]

private theorem ambiguous_nodup : ambiguous.procedures.Nodup :=
  List.nodup_cons.mpr ⟨red_rival_fresh, unambiguous_nodup⟩

open Classical in
private noncomputable def coldCharge (term : Term limits) : Effort :=
  if term = openEntry ∨ term = succeeds then ⟨2, 2, 0⟩ else ⟨3, 2, 0⟩

private theorem cold_outline (term : Term limits) (member : term ∈ ambiguous.procedures) :
    Derives prices empty (install empty term) .study
      (Completed (install empty term) term) term (coldCharge term).work (coldCharge term).live := by
  simp only [ambiguous, install, unambiguous, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp [coldCharge, Ne.symm recall_ne_rival, Ne.symm check_ne_rival]
    exact require_outline origin red Derives.decline
  · simp [coldCharge]
    exact Derives.recall (show field.sites.length ≤ limits.arity by decide)
  · simp [coldCharge]
    exact require_outline origin red Derives.stop
  · simp [coldCharge, Ne.symm recall_ne_blue, Ne.symm succeeds_ne_blue]
    exact require_outline origin blue Derives.decline

private def redTask (_ : Unit) : Task Unit (Board limits) :=
  ⟨⟨()⟩, fun _ board => board = redBoard, fun _ => ⟨redBoard, rfl⟩⟩

private noncomputable def redFamily (tag : Unit) : Representation (redTask tag) (Board limits) (Board limits) :=
  .ofDisplay (redTask tag) (fun _ => redBoard) (fun {_ _} _ => Subsingleton.elim _ _) some

private noncomputable def redDisplay : (redFamily ()).ValidDisplay :=
  ⟨redBoard, ⟨(), rfl⟩⟩

private theorem solves_red {memory : Memory limits} {calibration : Overlap.Law} {effort : Effort}
    (correct : Guarantees prices calibration memory redBoard
      (fun output measured => output = redBoard ∧ measured = effort)) :
    Solves redFamily prices calibration memory := by
  intro tag display
  have same : display.val = redBoard := by
    obtain ⟨_, same⟩ := display.property
    exact same.symm
  rw [same]
  exact ⟨correct.1, fun trace output submitted => ⟨output, rfl, (correct.2 trace output submitted).1⟩⟩

private def edgeless (vertices : List (Term limits)) (unique : vertices.Nodup) (entry : Term limits) :
    DAG.Organization limits where
  dag := ⟨vertices, unique, fun _ _ => False, fun _ _ impossible => impossible.elim,
    fun _ impossible => impossible, fun _ _ _ impossible _ => impossible⟩
  entry := entry

private def baselineDAG : DAG.Organization limits :=
  edgeless unambiguous.procedures unambiguous_nodup openEntry

private def rivalDAG : DAG.Organization limits :=
  edgeless ambiguous.procedures ambiguous_nodup openEntry

private def directedDAG : DAG.Organization limits :=
  edgeless ambiguous.procedures ambiguous_nodup succeeds

private theorem roots_prepare {vertices : List (Term limits)} {unique : vertices.Nodup}
    {entry : Term limits} (known : entry ∈ vertices) (included : vertices ⊆ ambiguous.procedures) :
    ∃ cost, DAG.Prepares prices capacity (edgeless vertices unique entry) cost := by
  refine ⟨_, known, enough_addresses.of_subset included, coldCharge, ?_, rfl⟩
  intro term member
  have noAncestors : (edgeless vertices unique entry).ancestors term = empty := by
    have noProcedures : ((edgeless vertices unique entry).ancestors term).procedures = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro prior acquired
      exact ((edgeless vertices unique entry).mem_ancestors prior term).mp acquired
    exact congrArg (fun terms => (⟨terms, none⟩ : Memory limits)) noProcedures
  rw [noAncestors]
  exact cold_outline term (included member)

/-- Each vertex is legally acquirable at unit prices under the same address capacity,
and both preparations pay for the same standing entry. -/
theorem red_dags_preparable :
    (∃ cost, DAG.Prepares prices capacity baselineDAG cost) ∧
    (∃ cost, DAG.Prepares prices capacity rivalDAG cost) :=
  ⟨roots_prepare List.mem_cons_self (fun _ member => List.mem_cons_of_mem _ member),
    roots_prepare (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ member => member)⟩

/-- The rival DAG adds just the red decline. Both DAGs have the same entry and no prerequisites. -/
theorem red_dag_adds_one_vertex :
    (∀ term, term ∈ rivalDAG.dag.vertices ↔ term = declinesOnRed ∨ term ∈ baselineDAG.dag.vertices) ∧
    declinesOnRed ∉ baselineDAG.dag.vertices ∧
    rivalDAG.entry = baselineDAG.entry :=
  ⟨fun _ => List.mem_cons, red_rival_fresh, rfl⟩

/-- Every legal preparation of the rival DAG exposes a decline on the same red input. -/
theorem rival_dag_infeasible (calibration : Overlap.Law) (footprint : Check (fun _ : Unit => Unit) → Prop) :
    ¬ DAG.Feasible redFamily prices calibration capacity rivalDAG footprint := by
  rintro ⟨_, _, solves, _⟩
  obtain ⟨⟨entry, _, standing, finishes⟩, _⟩ := solves () redDisplay
  change some openEntry = some entry at standing
  obtain rfl := Option.some.inj standing
  exact rival_defeats_recall List.mem_cons_self finishes

/-- Adding the red decline strictly worsens the recall DAG at every recognition price,
including a zero surcharge. The baseline preparation succeeds on the same input. -/
theorem red_rival_strictly_worsens_dag (calibration : Overlap.Law) :
    DAG.StrictlyDominatesAt redFamily redFamily prices calibration capacity baselineDAG rivalDAG := by
  obtain ⟨cost, preparation⟩ := red_dags_preparable.1
  have baselineFeasible : DAG.Feasible redFamily prices calibration capacity baselineDAG
      (checks redFamily prices calibration unambiguous cost) :=
    ⟨cost, preparation, solves_red (successful_recall calibration), rfl⟩
  constructor
  · intro footprint feasible
    exact (rival_dag_infeasible calibration footprint feasible).elim
  · intro reverse
    obtain ⟨footprint, feasible, _⟩ := reverse _ baselineFeasible
    exact rival_dag_infeasible calibration footprint feasible

/-- Directing the entry to the red check restores feasibility at the shared capacity.
Its sole execution read charges the red rival's profile. -/
theorem directed_red_dag_feasible (calibration : Overlap.Law) :
    (∃ footprint, DAG.Feasible redFamily prices calibration capacity directedDAG footprint) ∧
    Guarantees prices calibration directedDAG.memory redBoard
      (fun output effort => output = redBoard ∧ effort = ⟨2 + calibration.price ⟨[1], [1]⟩, 1, 0⟩) := by
  have known : succeeds ∈ ambiguous.procedures := by
    simp [ambiguous, install, unambiguous]
  obtain ⟨cost, preparation⟩ := roots_prepare (unique := ambiguous_nodup) known (fun _ member => member)
  have correct := directed_entry_pays_for_red_rival calibration
  exact ⟨⟨_, cost, preparation, solves_red correct, rfl⟩, correct⟩

private def loopsOnRed : Term limits := .require redTest openEntry
private def looping : Memory limits := ⟨[openEntry, succeeds, loopsOnRed], some openEntry⟩
private def loopResponse : Consequence limits := .enter openEntry

private theorem loop_available : looping.OpenCases field redBoard loopResponse := by
  refine ⟨loopsOnRed, by simp [looping], [redFact], ?_, ?_⟩
  · exact List.mem_cons_self
  · rw [red_observation]
    exact fun _ member => member

/-- A learned branch returning to the standing recall defeats its guarantee even when another
enabled response submits immediately. -/
theorem recall_self_loop_with_success :
    (∃ trace, Submitted looping redBoard trace redBoard) ∧
      (∃ interval, Step looping (State.start openEntry redBoard) interval (State.start openEntry redBoard)) ∧
      ¬ Guarantees prices law looping redBoard (fun _ _ => True) := by
  have successfulChoice : looping.OpenCases field redBoard success := by
    refine ⟨succeeds, by simp [looping], [redFact], ?_, ?_⟩
    · exact List.mem_cons_self
    · rw [red_observation]
      exact fun _ member => member
  have loop : Step looping (State.start openEntry redBoard)
      (recallResult looping field redBoard [] loopResponse).1 (State.start openEntry redBoard) :=
    Step.recall _ _ _ _ loop_available
  refine ⟨⟨_, openEntry, by simp [looping], rfl, Run.step (Step.recall _ _ _ _ successfulChoice) (Run.refl _)⟩,
    ⟨_, loop⟩, ?_⟩
  rintro ⟨⟨entry, _, standing, finishes⟩, _⟩
  change some openEntry = some entry at standing
  obtain rfl := Option.some.inj standing
  exact Finishes.not_loop loop finishes

private def adjacent : Offset limits := ⟨(1, 0), by decide⟩
private def blankFact : Fact limits := (adjacent, none)
private def pairField : Field limits := ⟨[origin, adjacent], by decide, by decide⟩
private def pairCases : Cases pairField := ⟨[⟨[some red, none], rfl⟩], by simp⟩
private def declinesOnPair : Term limits := .branch pairField pairCases (fun _ => .decline)
private def partialMemory : Memory limits := ⟨[openEntry, succeeds, declinesOnPair], some openEntry⟩

private theorem pair_case : casesAt declinesOnPair = [([redFact, blankFact], decline)] := rfl
private theorem pair_memory : partialMemory.associations = [([redFact], success), ([redFact, blankFact], decline)] := rfl

open Classical in
/-- Red suggests a learned red-and-blank response even though the unary recall never pays to sample the blank. -/
theorem partial_cue_interferes_without_recall :
    Overlap.profile partialMemory.associations (field.observe redBoard).facts success = ⟨[1], [1]⟩ ∧
      ¬ partialMemory.OpenCases field redBoard decline := by
  have compatible : Overlap.Compatible [redFact, blankFact] [redFact] := by
    simp [Overlap.Compatible, redFact, blankFact, origin, adjacent]
  have compatibleRivals : Overlap.compatibleResponses partialMemory.associations [redFact] success = [decline] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (Overlap.compatibleResponses_nodup _ _ _) (by simp)).mpr
    intro response
    rw [Overlap.mem_compatibleResponses, pair_memory]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨other, _, ⟨_, rfl⟩ | ⟨_, rfl⟩, _, _⟩
      · exact (other rfl).elim
      · rfl
    · rintro rfl
      exact ⟨decline_ne_success, _, Or.inr ⟨rfl, rfl⟩,
        ⟨redFact, List.mem_cons_self, List.mem_cons_self⟩, compatible⟩
  have factRivals : Overlap.factResponses partialMemory.associations redFact success = [decline] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (Overlap.factResponses_nodup _ _ _) (by simp)).mpr
    intro response
    rw [Overlap.mem_factResponses, pair_memory]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨other, _, ⟨_, rfl⟩ | ⟨_, rfl⟩, _⟩
      · exact (other rfl).elim
      · rfl
    · rintro rfl
      exact ⟨decline_ne_success, _, Or.inr ⟨rfl, rfl⟩, List.mem_cons_self⟩
  constructor
  · rw [red_observation, Overlap.profile_single_fact, compatibleRivals, factRivals]
    rfl
  · rintro ⟨term, learned, cue, associated, full⟩
    change term ∈ [openEntry, succeeds, declinesOnPair] at learned
    simp only [List.mem_cons, List.not_mem_nil, or_false] at learned
    rcases learned with rfl | rfl | rfl
    · cases associated
    · rw [red_case] at associated
      exact decline_ne_success (Prod.mk.inj (List.mem_singleton.mp associated)).2
    · rw [pair_case] at associated
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp associated)
      have readBlank := full (a := blankFact) (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [red_observation, List.mem_singleton] at readBlank
      exact (by decide : blankFact ≠ redFact) readBlank

end Ink.Control.Examples
