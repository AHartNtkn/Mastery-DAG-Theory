import InkExecution

/-! Red and blue controls for learned alternatives and directed entry. -/

set_option autoImplicit false

namespace Ink.Control.Examples

open SkillModel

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
private def ambiguous : Memory limits := ⟨unambiguous.procedures ++ [declinesOnRed], some openEntry⟩
private def directed : Memory limits := { ambiguous with entry := some succeeds }

private def redFact : Fact limits := (origin, some red)
private def blueFact : Fact limits := (origin, some blue)
private def success : Consequence limits := .reply true
private def decline : Consequence limits := .enter .decline

private theorem red_ne_blue : redFact ≠ blueFact := by decide
private theorem decline_ne_success : decline ≠ success := by simp [decline, success]

private theorem red_observation : (field.observe redBoard).facts = [redFact] := rfl

private theorem red_case : casesAt succeeds = [([redFact], success)] := rfl
private theorem blue_case : casesAt declinesOnBlue = [([blueFact], decline)] := rfl
private theorem competing_case : casesAt declinesOnRed = [([redFact], decline)] := rfl

private theorem red_memory : unambiguous.associations = [([redFact], success), ([blueFact], decline)] := rfl
private theorem red_memory_extended :
    ambiguous.associations = [([redFact], success), ([blueFact], decline), ([redFact], decline)] := rfl

private theorem share_singleton {fact : Fact limits} : Overlap.Shares [fact] [redFact] ↔ fact = redFact := by
  simp [Overlap.Shares, eq_comm]

open Classical in
/-- A learned blue decline has no overlap on red, while adding a red decline contributes both rival counts. -/
theorem red_profiles :
    Overlap.profile unambiguous.associations (field.observe redBoard).facts success = ⟨0, []⟩ ∧
    Overlap.profile ambiguous.associations (field.observe redBoard).facts success = ⟨1, [1]⟩ := by
  rw [red_observation, Overlap.profile_single_fact, Overlap.profile_single_fact]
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
      · exact (other rfl).elim
      · rfl
      · rfl
    · rintro rfl
      exact ⟨decline_ne_success, [redFact], Or.inr (Or.inr ⟨rfl, rfl⟩),
        share_singleton.mpr rfl, by simp [Overlap.Compatible]⟩
  have individualExtended : Overlap.factResponses ambiguous.associations redFact success = [decline] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (Overlap.factResponses_nodup _ _ _) (by simp)).mpr
    intro response
    simp only [Overlap.mem_factResponses, red_memory_extended, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨other, cue, ⟨_, rfl⟩ | (⟨_, rfl⟩ | ⟨_, rfl⟩), _⟩
      · exact (other rfl).elim
      · rfl
      · rfl
    · rintro rfl
      exact ⟨decline_ne_success, [redFact], Or.inr (Or.inr ⟨rfl, rfl⟩), List.mem_cons_self⟩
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

private theorem competing_available : ambiguous.OpenCases field redBoard decline := by
  refine ⟨declinesOnRed, by simp [ambiguous], [redFact], ?_, ?_⟩
  · simp [competing_case]
  · rw [red_observation]
    exact fun _ member => member

private def prices : Weights := ⟨1, 1, 1, 1, 1, by decide⟩
private def law : Overlap.Law := Overlap.additiveLaw 2 id (by decide) rfl (fun order => order)

private noncomputable def onlyRead : Interval := (recallResult unambiguous field redBoard [] success).1

private theorem onlyRead_price : charge prices law [onlyRead] = ⟨2, 1, 0⟩ := by
  have profile := red_profiles.1
  change charge prices law [readMoment unambiguous (field.observe redBoard).facts success (physical (limits := limits) [] 2 1 0)] = _
  simp [charge, readMoment, physical, profile, prices, law, Overlap.additiveLaw]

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
theorem successful_recall : Guarantees prices law unambiguous redBoard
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
      exact ⟨rfl, onlyRead_price⟩

private theorem false_reply_cannot_finish {memory : Memory limits} {board : Board limits}
    (finishes : Finishes memory (State.returned board false)) : False := by
  change Finishes memory ⟨board, .reply false, []⟩ at finishes
  cases finishes with
  | advance enabled _ =>
    obtain ⟨_, _, step⟩ := enabled
    exact no_step_at_reply step

/-- A newly learned red alternative defeats automatic recall by allowing a terminating decline. -/
theorem new_alternative_defeats_recall :
    ¬ Guarantees prices law ambiguous redBoard (fun _ _ => True) := by
  rintro ⟨⟨entry, _, standing, finishes⟩, _⟩
  change some openEntry = some entry at standing
  obtain rfl := Option.some.inj standing
  change Finishes ambiguous ⟨redBoard, .enter (.recall field), []⟩ at finishes
  cases finishes with
  | advance _ all =>
    have afterRecall := all (Step.recall redBoard [] field decline competing_available)
    change Finishes ambiguous ⟨redBoard, .enter .decline, []⟩ at afterRecall
    cases afterRecall with
    | advance _ next =>
      exact false_reply_cannot_finish (next (Step.decline redBoard []))

private theorem branch_response : branchResponse field (passing redTest) (fun _ => .stop) redBoard = success := rfl

private noncomputable def directedRead : Interval :=
  readMoment directed (field.observe redBoard).facts success (physical (limits := limits) [] 2 1 0)

private theorem directed_step :
    Step directed (State.start succeeds redBoard) directedRead (State.returned redBoard true) := by
  have stepped := Step.branch (memory := directed) redBoard [] field (passing redTest) (fun _ => .stop)
  rw [branch_response] at stepped
  exact stepped

private theorem directed_step_unique {interval : Interval} {next : State limits}
    (step : Step directed (State.start succeeds redBoard) interval next) :
    interval = directedRead ∧ next = State.returned redBoard true := by
  change Step directed ⟨redBoard, .enter (.branch field (passing redTest) (fun _ => .stop)), []⟩ interval next at step
  cases step with
  | branch =>
    rw [branch_response]
    exact ⟨rfl, rfl⟩

private theorem directed_read_price : charge prices law [directedRead] = ⟨5, 1, 0⟩ := by
  have overlap := red_profiles.2
  change charge prices law [readMoment directed (field.observe redBoard).facts success (physical (limits := limits) [] 2 1 0)] = _
  have same : directed.associations = ambiguous.associations := rfl
  simp [charge, readMoment, physical, same, overlap, prices, law, Overlap.additiveLaw]

/-- Directed entry still succeeds with the red rival present and pays the corresponding surcharge. -/
theorem directed_entry_pays_for_red_rival : Guarantees prices law directed redBoard
    (fun output effort => output = redBoard ∧ effort = ⟨5, 1, 0⟩) := by
  constructor
  · refine ⟨succeeds, by simp [directed, ambiguous, unambiguous], rfl, ?_⟩
    apply Finishes.advance
    · exact ⟨directedRead, State.returned redBoard true, directed_step⟩
    · intro _ _ step
      obtain ⟨_, rfl⟩ := directed_step_unique step
      exact Finishes.submit redBoard
  · rintro trace output ⟨entry, _, standing, run⟩
    change some succeeds = some entry at standing
    obtain rfl := Option.some.inj standing
    change Run directed ⟨redBoard, .enter (.branch field (passing redTest) (fun _ => .stop)), []⟩
      trace ⟨output, .reply true, []⟩ at run
    cases run with
    | step head remaining =>
      obtain ⟨rfl, next⟩ := directed_step_unique head
      rw [next] at remaining
      obtain ⟨rfl, rfl⟩ := finished_run remaining
      exact ⟨rfl, directed_read_price⟩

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
    Overlap.profile partialMemory.associations (field.observe redBoard).facts success = ⟨1, [1]⟩ ∧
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
