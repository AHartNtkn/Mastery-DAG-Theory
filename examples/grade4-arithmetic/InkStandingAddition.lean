import InkAdditionWorksheet
import InkCodeExecution
import InkDAGPercolation

/-! Four organizations for natural-number addition on the canonical aligned decimal
worksheet. The same written sweep performs the task in every case. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkStandingAddition

open Ink Ink.Control SkillModel Contracts
open Grade4.InkDecimal

inductive Plan where
  | direct
  | facts
  | column
  | factsColumn

abbrev factTerm : Term limits := Term.ofCode digitFacts
abbrev columnTerm : Term limits := Term.ofCode column
abbrev sweepTerm : Term limits := Term.ofCode program

def vertices : Plan → List (Term limits)
  | .direct => [sweepTerm]
  | .facts => [factTerm, sweepTerm]
  | .column => [columnTerm, sweepTerm]
  | .factsColumn => [factTerm, columnTerm, sweepTerm]

/-- The prerequisite relation includes the strict transitive edge in the last plan. -/
inductive Before : Plan → Term limits → Term limits → Prop where
  | factsSweep : Before .facts factTerm sweepTerm
  | columnSweep : Before .column columnTerm sweepTerm
  | bothFactsColumn : Before .factsColumn factTerm columnTerm
  | bothColumnSweep : Before .factsColumn columnTerm sweepTerm
  | bothFactsSweep : Before .factsColumn factTerm sweepTerm

def organization (plan : Plan) : DAG.Organization limits where
  vertices := vertices plan
  nodup := by cases plan <;> simp [vertices, Term.ofCode, Term.splice, digitFacts, column, finishColumn, program]
  before := Before plan
  ends := by intro _ _ edge; cases edge <;> simp [vertices]
  irrefl := by intro term edge; cases edge
  trans := by intro _ _ _ first second; cases first <;> cases second; exact .bothFactsSweep

/-- The memory of a learner who has mastered a plan and starts from the sweep. -/
abbrev mastered (plan : Plan) : Memory limits := (organization plan).memory sweepTerm

private theorem entry_learned (plan : Plan) : sweepTerm ∈ (organization plan).vertices := by
  cases plan <;> simp [organization, vertices]

/-- A common sufficient capacity, computed from the largest written address list. -/
noncomputable def capacity : Nat :=
  max (max (mastered .direct).addresses.length (mastered .facts).addresses.length)
    (max (mastered .column).addresses.length (mastered .factsColumn).addresses.length)

private theorem fits (plan : Plan) : Ink.Control.Fits capacity (mastered plan) := by
  classical
  let addresses := (mastered plan).addresses
  have room : addresses.length ≤ capacity := by
    cases plan <;> dsimp [addresses, capacity] <;> omega
  let encode (address : {value // value ∈ addresses}) : Fin capacity :=
    ⟨addresses.idxOf address.val, Nat.lt_of_lt_of_le
      (List.idxOf_lt_length_iff.mpr address.property) room⟩
  refine ⟨encode, ?_⟩
  intro a b same
  apply Subtype.ext
  have index : addresses.idxOf a.val = addresses.idxOf b.val := congrArg Fin.val same
  have found (address : {value // value ∈ addresses}) :
      addresses[addresses.idxOf address.val]'(List.idxOf_lt_length_iff.mpr address.property) =
        address.val := List.getElem_idxOf _
  calc
    a.val = addresses[addresses.idxOf a.val]'(List.idxOf_lt_length_iff.mpr a.property) := (found a).symm
    _ = addresses[addresses.idxOf b.val]'(List.idxOf_lt_length_iff.mpr b.property) := by
      simp only [index]
    _ = b.val := found b

private theorem completed_of_eval {memory : Memory limits} {code : Code limits}
    {fuel : Nat} {input output : Board limits} {accepted : Bool}
    {trace : SkillModel.Trace (Code limits)}
    (ran : eval fuel code input = some ((output, accepted), trace)) :
    Study.Completed memory (Term.ofCode code) input := by
  obtain ⟨actual, path, _⟩ := ofCode_execution ran memory []
  exact ⟨output, accepted, actual, path.run⟩

/-- Reuse is justified by a completed run that enters the guarded body. -/
private theorem sweep_scope (memory : Memory limits) :
    ∃ board, Study.SweepHead memory (Study.Completed memory sweepTerm)
      hasColumn columnTerm board ∧ sees board hasColumn = true := by
  obtain ⟨output, trace, ran, _⟩ := solves_addition (0, 0)
  exact ⟨display (0, 0), .entry (completed_of_eval ran), (sweep_starts_digit_pair 0 0).2⟩

private theorem column_scope (memory : Memory limits) :
    ∃ board, Study.Completed memory columnTerm board := by
  obtain ⟨⟨output, accepted⟩, actions, fuel, trace, ran⟩ := column_starts_digit_pair 0 0
  exact ⟨display (0, 0), completed_of_eval (Procedure.eval_iff_exists_actions.mpr ⟨actions, ran⟩)⟩

/-- The decisions of the column after its digit fact. -/
private def carryDecisions : List (Installation.Key limits) := Installation.keys (Term.ofCode finishColumn)

private abbrev factDecision : Installation.Key limits := .lookup pairTable

private abbrev sweepDecision : Installation.Key limits := .sweep hasColumn columnTerm .stop

-- The four tables deposit at distinct ports, and the sweep has a control key.
private def decisionPort : Installation.Key limits → Option (Offset limits)
  | .lookup table => some table.target
  | _ => none

private theorem decisions_nodup :
    ((sweepDecision :: factDecision :: carryDecisions).map Installation.Key.withoutDestinations).Nodup := by
  apply List.Pairwise.of_map (S := (· ≠ ·)) decisionPort
    (fun _ _ different same => different (congrArg decisionPort same))
  decide

section Study

variable {earlier resulting : Memory limits} {scope : Study.Scope limits}

private theorem studyFact :
    Study.Derives weights earlier resulting .study scope factTerm [factDecision] 4 4 :=
  .lookup .stop

private theorem studyTail :
    Study.Derives weights earlier resulting .study scope (Term.ofCode finishColumn) carryDecisions 11 4 :=
  .lookup (.lookup (.lookup (.move .stop)))

private theorem studyColumn :
    Study.Derives weights earlier resulting .study scope columnTerm (factDecision :: carryDecisions) 15 4 :=
  .lookup studyTail

private theorem reuseFact (known : factTerm ∈ earlier.procedures) (invoked : ∃ board, scope board) :
    Study.Derives weights earlier resulting .study scope columnTerm carryDecisions 15 4 :=
  .reuse (source := digitFacts) invoked known (.lookup .stop) studyTail

private theorem reuseColumn (known : columnTerm ∈ earlier.procedures) (invoked : ∃ board, scope board) :
    Study.Derives weights earlier resulting .study scope columnTerm [] 15 3 :=
  .reuse (source := column) (rest := .stop) invoked known
    (.lookup (.lookup (.lookup (.lookup (.move .stop))))) .stop

end Study

/-- A new decision differs, apart from its destinations, from those of a mastered procedure. -/
private theorem fresh_of_apart {prior : Term limits} {learned : List (Installation.Key limits)}
    (apart : ((Installation.keys prior ++ learned).map Installation.Key.withoutDestinations).Nodup) :
    ∀ key ∈ learned, ¬ Study.Demands prior key.withoutDestinations := by
  rintro key member ⟨mastered, keyed, same⟩
  rw [List.map_append, List.nodup_append] at apart
  exact apart.2.2 _ (List.mem_map.mpr ⟨mastered, keyed, rfl⟩) _ (List.mem_map.mpr ⟨key, member, rfl⟩) same

/-- The least effort of each skill when its declared ancestors are mastered. -/
private def leastEffort (plan : Plan) : Term limits → Nat
  | .sweep .. => match plan with
      | .direct => 197
      | .facts => 97
      | .column | .factsColumn => 19
  | .inferAt _ .stop => 104
  | _ => match plan with
      | .factsColumn => 93
      | _ => 193

/-- Each skill can be learned at its listed effort and at no lower one. -/
private theorem least_effort (plan : Plan) (term : Term limits) (vertex : term ∈ (organization plan).vertices) :
    Study.LearnsAt weights ((organization plan).ancestors term) term (leastEffort plan term) ∧
    ∀ effort, Study.LearnsAt weights ((organization plan).ancestors term) term effort →
      leastEffort plan term ≤ effort := by
  have known {prior : Term limits} (before : Before plan prior term) :
      prior ∈ ((organization plan).ancestors term).procedures :=
    ((organization plan).mem_ancestors _ _).mpr before
  have listed {prior : Term limits} (member : prior ∈ ((organization plan).ancestors term).procedures) :
      Before plan prior term := ((organization plan).mem_ancestors _ _).mp member
  have whole := decisions_nodup
  have inside := (List.nodup_cons.mp whole).2
  have exact {learned : List (Installation.Key limits)} {work peak least : Nat}
      (derives : Study.Derives weights ((organization plan).ancestors term)
        (Study.install ((organization plan).ancestors term) term) .study
        (Study.Completed (Study.install ((organization plan).ancestors term) term) term) term learned work peak)
      (part : learned ⊆ Installation.keys term)
      (distinct : (learned.map Installation.Key.withoutDestinations).Nodup)
      (fresh : ∀ prior, Before plan prior term →
        ((Installation.keys prior ++ learned).map Installation.Key.withoutDestinations).Nodup)
      (total : 1 * Study.practiceTicks term + 1 * (learned.map Installation.Key.weight).sum = least) :
      Study.LearnsAt weights ((organization plan).ancestors term) term least ∧
        ∀ effort, Study.LearnsAt weights ((organization plan).ancestors term) term effort → least ≤ effort :=
    total ▸ derives.least_effort distinct (fun key member => ⟨key, part member, rfl⟩)
      (fun key member prior acquired => fresh_of_apart (fresh prior (listed acquired)) key member)
  have control : ((factDecision :: carryDecisions ++ [sweepDecision]).map
      Installation.Key.withoutDestinations).Nodup :=
    ((List.perm_append_singleton _ _).map _).nodup_iff.mpr whole
  have carryLast : ((Installation.keys factTerm ++ carryDecisions).map
      Installation.Key.withoutDestinations).Nodup := inside
  have controlAfterFact : ((Installation.keys factTerm ++ [sweepDecision]).map
      Installation.Key.withoutDestinations).Nodup := by
    refine control.sublist (List.Sublist.map _ ?_)
    exact List.Sublist.cons_cons _ (List.sublist_append_right _ _)
  cases plan with
  | direct =>
    obtain rfl := List.mem_singleton.mp (show term ∈ [sweepTerm] from vertex)
    exact exact (.sweep studyColumn .stop) (List.Subset.refl _) whole
      (fun _ before => by cases before) (by decide +kernel)
  | facts =>
    have member : term ∈ [factTerm, sweepTerm] := vertex
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact exact studyFact (List.Subset.refl _) (by simp) (fun _ before => by cases before) (by decide +kernel)
    · refine exact (.sweep (reuseFact (known .factsSweep) (sweep_scope _)) .stop) ?_ ?_ ?_ (by decide +kernel)
      · exact List.cons_subset_cons _ (List.subset_cons_self _ _)
      · exact whole.sublist (List.Sublist.map _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
      · intro _ before
        cases before
        exact ((List.Perm.swap _ _ _).map _).nodup_iff.mpr whole
  | column =>
    have member : term ∈ [columnTerm, sweepTerm] := vertex
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact exact studyColumn (List.Subset.refl _) inside (fun _ before => by cases before) (by decide +kernel)
    · refine exact (.sweep (reuseColumn (known .columnSweep) (sweep_scope _)) .stop) ?_ (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_
        (by decide +kernel)
      · exact List.cons_subset_cons _ (List.nil_subset _)
      · intro _ before
        cases before
        exact control
  | factsColumn =>
    have member : term ∈ [factTerm, columnTerm, sweepTerm] := vertex
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact exact studyFact (List.Subset.refl _) (by simp) (fun _ before => by cases before) (by decide +kernel)
    · refine exact (reuseFact (known .bothFactsColumn) (column_scope _)) ?_ ?_ ?_ (by decide +kernel)
      · exact List.subset_cons_self _ _
      · exact (List.nodup_cons.mp inside).2
      · intro _ before
        cases before
        exact carryLast
    · refine exact (.sweep (reuseColumn (known .bothColumnSweep) (sweep_scope _)) .stop) ?_ (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_
        (by decide +kernel)
      · exact List.cons_subset_cons _ (List.nil_subset _)
      · intro _ before
        cases before
        · exact control
        · exact controlAfterFact

/-- The least total effort and the least greatest effort of each plan. -/
def cost : Plan → SkillCost
  | .direct => ⟨197, 197, 0, 0, 0⟩
  | .facts => ⟨201, 104, 0, 0, 0⟩
  | .column => ⟨212, 193, 0, 0, 0⟩
  | .factsColumn => ⟨216, 104, 0, 0, 0⟩

/-- No way of studying a plan improves on its listed cost in either coordinate, and one way attains both. -/
theorem least (plan : Plan) : DAG.Least weights capacity (organization plan) (cost plan) := by
  have total : cost plan = DAG.preparationCharge (organization plan) (leastEffort plan) := by
    cases plan <;> rfl
  refine ⟨⟨fits plan, leastEffort plan, fun term vertex => (least_effort plan term vertex).1, total⟩, ?_⟩
  rintro _ ⟨_, effort, learned, rfl⟩
  rw [total]
  exact DAG.preparationCharge_le fun term vertex => (least_effort plan term vertex).2 _ (learned term vertex)

/-- Every plan teaches the same task from the same worksheet convention. -/
theorem solves (plan : Plan) (law : Overlap.Law) :
    Study.Solves InkAdditionRepresentation.canonical weights law (mastered plan) := by
  intro tag displayed
  let input := (InkAdditionRepresentation.canonical tag).abstractInput displayed
  have shown : display input = displayed.val :=
    congrArg Subtype.val (Representation.encode_abstractInput displayed)
  obtain ⟨output, trace, ran, answer⟩ := solves_addition input
  obtain ⟨actual, _, guaranteed⟩ :=
    ofCode_guarantees (memory := mastered plan) (prices := weights) (law := law) ran (entry_learned plan) rfl
  refine ⟨?_, ?_⟩
  · rw [← shown]
    exact guaranteed.1
  · intro billed board submitted
    rw [← shown] at submitted
    obtain ⟨rfl, _⟩ := guaranteed.2 billed board submitted
    exact ((InkAdditionRepresentation.canonical tag).accepts_readout_iff displayed board).mpr
      ⟨input.1 + input.2, answer, rfl⟩

/-- Addition with no demand on performance. The four plans perform it with the same procedure. -/
private def anyPerformance : DAG.Standard fun _ : Unit => Nat × Nat := fun _ _ _ => True

theorem teaches (plan : Plan) :
    DAG.TeachesIn InkAdditionWorksheet.presentation anyPerformance (organization plan) := by
  refine DAG.teachesIn_single fun tag => ⟨sweepTerm, entry_learned plan, fun displayed => ?_⟩
  obtain ⟨input, sets⟩ := displayed.property
  have shown := (InkAdditionWorksheet.sets_iff tag input _).mp sets
  let board : (InkAdditionRepresentation.canonical tag).ValidDisplay := ⟨displayed.val, input, shown⟩
  have asked : (InkAdditionRepresentation.canonical tag).abstractInput board = input :=
    display_injective ((congrArg Subtype.val (Representation.encode_abstractInput board)).trans shown.symm)
  obtain ⟨⟨entry, _, standing, finishes⟩, correct⟩ := solves plan Overlap.zeroLaw tag board
  obtain rfl := Option.some.inj standing
  refine ⟨finishes, fun trace output submitted => ⟨?_, True.intro⟩⟩
  obtain ⟨total, read, accepted⟩ := correct trace output submitted
  refine ⟨total, (InkAdditionWorksheet.worksheet tag).abstractOutput_eq
    (InkAdditionWorksheet.gives_of_readout tag read), ?_⟩
  rw [(InkAdditionWorksheet.worksheet tag).abstractInput_eq displayed sets, ← asked]
  exact accepted

private theorem dominates_iff (candidate baseline : Plan) :
    DAG.DominatesAt InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation anyPerformance
        weights capacity (organization candidate) (organization baseline) ↔
      (cost candidate).investment ≤ (cost baseline).investment ∧ (cost candidate).peak ≤ (cost baseline).peak :=
  DAG.dominatesAt_iff_least (teaches candidate) (teaches baseline) (least candidate) (least baseline)

/-- Teaching the digit facts first costs four more units in total and almost halves the hardest
step. Neither plan is better outright. -/
theorem facts_first_is_a_tradeoff : DAG.TradesOff weights capacity (organization .direct) (organization .facts) :=
  ⟨_, _, least .direct, least .facts, by decide, by decide⟩

/-- With the whole column as the only stepping stone, almost everything is still learned in one
step. Facts first is better on both axes. -/
theorem facts_better_than_column :
    DAG.StrictlyDominatesAt InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      anyPerformance weights capacity (organization .facts) (organization .column) :=
  ⟨(dominates_iff _ _).mpr (by decide), fun reverse => absurd ((dominates_iff _ _).mp reverse) (by decide)⟩

/-- Once the facts come first, a separate column adds its own work and lightens no harder step. -/
theorem column_adds_nothing_after_facts :
    DAG.StrictlyDominatesAt InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      anyPerformance weights capacity (organization .facts) (organization .factsColumn) :=
  ⟨(dominates_iff _ _).mpr (by decide), fun reverse => absurd ((dominates_iff _ _).mp reverse) (by decide)⟩

private theorem facts_cover : Cover (organization .facts) factTerm sweepTerm :=
  ⟨.factsSweep, by rintro ⟨_, first, second⟩; cases first; cases second⟩

private theorem column_cover : Cover (organization .column) columnTerm sweepTerm :=
  ⟨.columnSweep, by rintro ⟨_, first, second⟩; cases first; cases second⟩

private theorem no_other_ancestors {plan : Plan} {first : Term limits}
    (only : ∀ prior, Before plan prior sweepTerm → prior = first) (prior : Term limits) :
    prior ∈ ((organization plan).otherAncestors first sweepTerm).procedures ↔
      prior ∈ ((organization .direct).ancestors sweepTerm).procedures := by
  rw [DAG.Organization.mem_otherAncestors, DAG.Organization.mem_ancestors]
  exact ⟨fun ⟨before, different⟩ => (different (only prior before)).elim, fun before => by cases before⟩

/-- Knowing the digit facts first reduces the effort of learning the sweep from 197 to 97. -/
theorem facts_help_the_sweep : DAG.Eases weights ((organization .facts).otherAncestors factTerm sweepTerm) factTerm sweepTerm := by
  refine ⟨97, (least_effort .facts sweepTerm (entry_learned .facts)).1.of_same_procedures
    fun prior => (DAG.install_otherAncestors facts_cover prior).symm, fun other learns => ?_⟩
  exact Nat.lt_of_lt_of_le (by decide : 97 < 197) ((least_effort .direct sweepTerm (entry_learned .direct)).2 _
    (learns.of_same_procedures (no_other_ancestors fun _ before => by cases before; rfl)))

/-- Knowing the whole column first reduces the effort of learning the sweep from 197 to 19. -/
theorem column_helps_the_sweep : DAG.Eases weights ((organization .column).otherAncestors columnTerm sweepTerm) columnTerm sweepTerm := by
  refine ⟨19, (least_effort .column sweepTerm (entry_learned .column)).1.of_same_procedures
    fun prior => (DAG.install_otherAncestors column_cover prior).symm, fun other learns => ?_⟩
  exact Nat.lt_of_lt_of_le (by decide : 19 < 197) ((least_effort .direct sweepTerm (entry_learned .direct)).2 _
    (learns.of_same_procedures (no_other_ancestors fun _ before => by cases before; rfl)))

/-- The digit facts are a justified prerequisite of the sweep, and so is the column. -/
theorem prerequisites_are_justified :
    DAG.Justified weights (organization .facts) ∧ DAG.Justified weights (organization .column) := by
  constructor
  · rintro _ _ ⟨before, _⟩
    cases before
    exact ⟨_, facts_help_the_sweep⟩
  · rintro _ _ ⟨before, _⟩
    cases before
    exact ⟨_, column_helps_the_sweep⟩

/-- Dropping either prerequisite while keeping both skills raises the total effort. -/
theorem dropping_prerequisites_costs {preparation : SkillCost} :
    (DAG.Prepares weights capacity (DAG.deleteCover (organization .facts) factTerm sweepTerm facts_cover)
        preparation → (cost .facts).investment < preparation.investment) ∧
    (DAG.Prepares weights capacity (DAG.deleteCover (organization .column) columnTerm sweepTerm column_cover)
        preparation → (cost .column).investment < preparation.investment) := by
  constructor
  · intro prepared
    obtain ⟨better, betterPrepared, _, strict⟩ := facts_help_the_sweep.deletion_costs facts_cover prepared
    exact Nat.lt_of_le_of_lt ((least .facts).2 _ betterPrepared).1 strict
  · intro prepared
    obtain ⟨better, betterPrepared, _, strict⟩ := column_helps_the_sweep.deletion_costs column_cover prepared
    exact Nat.lt_of_le_of_lt ((least .column).2 _ betterPrepared).1 strict

/-- The same two skills in the opposite order. -/
def sweepFirst : DAG.Organization limits where
  vertices := [sweepTerm, factTerm]
  nodup := by simp [Term.ofCode, Term.splice, digitFacts, program]
  before := fun first second => first = sweepTerm ∧ second = factTerm
  ends := by rintro _ _ ⟨rfl, rfl⟩; simp
  irrefl := by rintro _ ⟨rfl, same⟩; cases same
  trans := by rintro _ _ _ ⟨_, middle⟩ ⟨same, _⟩; cases middle.symm.trans same

/-- Postponing the facts leaves them to be learned inside the sweep. The total is no lower, and the
hardest step is almost twice as hard. -/
theorem facts_first_beats_facts_last :
    DAG.StrictlyDominatesAt InkAdditionWorksheet.presentation InkAdditionWorksheet.presentation
      anyPerformance weights capacity (organization .facts) sweepFirst := by
  have bounds : ∀ paid, DAG.Prepares weights capacity sweepFirst paid →
      201 ≤ paid.investment ∧ 197 ≤ paid.peak := by
    rintro _ ⟨_, effort, learned, rfl⟩
    have first := (least_effort .direct sweepTerm (entry_learned .direct)).2 _
      ((learned sweepTerm List.mem_cons_self).of_same_procedures fun prior => by
        rw [DAG.Organization.mem_ancestors, DAG.Organization.mem_ancestors]
        exact ⟨fun ⟨_, same⟩ => (by cases same), fun before => by cases before⟩)
    have second := (learned factTerm (List.mem_cons_of_mem _ List.mem_cons_self)).floor []
      List.nodup_nil (by simp) (by simp)
    change 197 ≤ effort sweepTerm at first
    change 4 ≤ effort factTerm at second
    change 201 ≤ effort sweepTerm + (effort factTerm + 0) ∧
      197 ≤ max (effort sweepTerm) (max (effort factTerm) 0)
    omega
  constructor
  · rintro budget ⟨_, paid, prepared, within⟩
    obtain ⟨total, greatest⟩ := bounds paid prepared
    exact ⟨teaches .facts, _, (least .facts).1, SkillCost.orderedCost.le_trans
      ⟨total, Nat.le_trans (by decide) greatest, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ within⟩
  · intro reverse
    obtain ⟨_, paid, prepared, within⟩ := reverse (cost .facts)
      ⟨teaches .facts, _, (least .facts).1, SkillCost.orderedCost.le_refl _⟩
    exact absurd (Nat.le_trans (bounds paid prepared).2 within.2.1) (by decide)

section SharedFacts

private abbrev factThen (step : UnitStep) : Term limits := .inferAt pairTable (.move step .stop)

private abbrev right : UnitStep := ⟨(1, 0), by decide⟩
private abbrev left : UnitStep := ⟨(-1, 0), by decide⟩

/-- Two skills that each look up a digit sum and then move on, learned independently. -/
def factsLearnedTwice : DAG.Organization limits where
  vertices := [factThen right, factThen left]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ absent => absent.elim
  irrefl := fun _ absent => absent
  trans := fun _ _ _ absent _ => absent

/-- The same two skills after a common prerequisite, the digit facts. -/
def factsLearnedOnce : DAG.Organization limits where
  vertices := [factTerm, factThen right, factThen left]
  nodup := by simp [Term.ofCode, Term.splice, digitFacts]
  before := fun first second => first = factTerm ∧ (second = factThen right ∨ second = factThen left)
  ends := by rintro _ _ ⟨rfl, rfl | rfl⟩ <;> simp
  irrefl := by rintro _ ⟨rfl, same | same⟩ <;> cases same
  trans := by rintro _ _ _ ⟨_, middle | middle⟩ ⟨same, _⟩ <;> cases middle.symm.trans same

private theorem fact_weight : factDecision.weight = 100 := by decide +kernel

/-- Two skills that need the same facts are cheaper to learn, in total and at the hardest step,
when the facts are mastered once beforehand. This holds although it adds a third skill. The two
unordered skills each pay for the facts, since their order does not promise that either helps the
other. -/
theorem shared_prerequisite_pays {size : Nat}
    (enough : Ink.Control.Fits size ⟨factsLearnedOnce.vertices, none⟩) :
    ∃ once, DAG.Prepares weights size factsLearnedOnce once ∧
      ∀ twice, DAG.Prepares weights size factsLearnedTwice twice →
        once.investment < twice.investment ∧ once.peak < twice.peak := by
  have factAlone : ∃ effort, Study.LearnsAt weights (factsLearnedOnce.ancestors factTerm) factTerm effort ∧
      effort ≤ 104 := (studyFact).learnsAt_within
  have reused (step : UnitStep) (before : factsLearnedOnce.before factTerm (factThen step)) :
      Study.LearnsAt weights (factsLearnedOnce.ancestors (factThen step)) (factThen step) 5 := by
    refine ⟨[factDecision], 5, _, .lookup (.move .stop), ?_⟩
    have mastered : Installation.unmastered (factsLearnedOnce.ancestors (factThen step)).procedures
        [factDecision] = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro key member
      obtain ⟨listed, absent⟩ := Installation.mem_unmastered.mp member
      obtain rfl := List.mem_singleton.mp listed
      exact absent (List.mem_flatMap.mpr ⟨factTerm, (factsLearnedOnce.mem_ancestors _ _).mpr before,
        List.mem_cons_self⟩)
    rw [mastered]
    rfl
  obtain ⟨factEffort, factLearned, factWithin⟩ := factAlone
  let effort (term : Term limits) : Nat := match term with
    | .inferAt _ .stop => factEffort
    | _ => 5
  refine ⟨_, ⟨enough, effort, ?_, rfl⟩, ?_⟩
  · intro term member
    change term ∈ [factTerm, factThen right, factThen left] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact factLearned
    · exact reused right ⟨rfl, Or.inl rfl⟩
    · exact reused left ⟨rfl, Or.inr rfl⟩
  · rintro _ ⟨_, others, learned, rfl⟩
    have cold (step : UnitStep) (member : factThen step ∈ factsLearnedTwice.vertices) :
        105 ≤ others (factThen step) := by
      have floor := (learned _ member).floor [factDecision] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
        (fun _ listed => List.mem_singleton.mp listed ▸ ⟨factDecision, List.mem_cons_self, rfl⟩)
        (fun _ _ _ acquired => (((factsLearnedTwice.mem_ancestors _ _).mp acquired) : False).elim)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fact_weight] at floor
      exact floor
    have first := cold right List.mem_cons_self
    have second := cold left (List.mem_cons_of_mem _ List.mem_cons_self)
    change factEffort + (5 + (5 + 0)) < others (factThen right) + (others (factThen left) + 0) ∧
      max factEffort (max 5 (max 5 0)) < max (others (factThen right)) (max (others (factThen left)) 0)
    omega

end SharedFacts

private abbrev Association := Observation limits × Consequence limits

private theorem column_cases_in_sweep (association : Association)
    (member : association ∈ (instructions columnTerm).flatMap casesAt) :
    association ∈ (instructions sweepTerm).flatMap casesAt := by
  obtain ⟨term, instruction, supported⟩ := List.mem_flatMap.mp member
  apply List.mem_flatMap.mpr
  refine ⟨term, ?_, supported⟩
  change term ∈ sweepTerm :: (instructions columnTerm ++ instructions (.stop : Term limits))
  exact List.mem_cons_of_mem _ (List.mem_append_left _ instruction)

private theorem same_associations_plain (association : Association) :
    association ∈ (mastered .column).associations ↔
      association ∈ (mastered .direct).associations := by
  change association ∈ (instructions columnTerm).flatMap casesAt ++
      ((instructions sweepTerm).flatMap casesAt ++ []) ↔
    association ∈ (instructions sweepTerm).flatMap casesAt ++ []
  simp only [List.append_nil, List.mem_append]
  exact ⟨fun member => member.elim (column_cases_in_sweep _) id, Or.inr⟩

private theorem same_associations_facts (association : Association) :
    association ∈ (mastered .factsColumn).associations ↔
      association ∈ (mastered .facts).associations := by
  change association ∈ (instructions factTerm).flatMap casesAt ++
      ((instructions columnTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])) ↔
    association ∈ (instructions factTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])
  simp only [List.append_nil, List.mem_append]
  exact ⟨fun member => member.elim Or.inl (fun rest => Or.inr (rest.elim (column_cases_in_sweep _) id)),
    fun member => member.elim Or.inl (fun rest => Or.inr (Or.inr rest))⟩

private theorem direct_associations_in_facts :
    (mastered .direct).associations ⊆ (mastered .facts).associations := by
  intro association member
  change association ∈ (instructions factTerm).flatMap casesAt ++
    ((instructions sweepTerm).flatMap casesAt ++ [])
  exact List.mem_append_right _ member

private theorem priced_mem {first second : Memory limits} (included : first.associations ⊆ second.associations) :
    Overlap.mapResponses Consequence.responseKey first.associations ⊆
      Overlap.mapResponses Consequence.responseKey second.associations := by
  intro association member
  obtain ⟨source, known, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨source, included known, rfl⟩

/-- The standalone column duplicates cases already supplied by the sweep. Both
organization pairs have identical recognition profiles on every read. -/
theorem column_preserves_profiles (observed : Observation limits) (selected : Consequence limits) :
    responseProfile (mastered .column) observed selected =
      responseProfile (mastered .direct) observed selected ∧
    responseProfile (mastered .factsColumn) observed selected =
      responseProfile (mastered .facts) observed selected := by
  classical
  constructor
  · exact Overlap.profile_extensional (fun association =>
      ⟨fun member => priced_mem (fun item => (same_associations_plain item).mp) member,
       fun member => priced_mem (fun item => (same_associations_plain item).mpr) member⟩) (fun _ => Iff.rfl) _
  · exact Overlap.profile_extensional (fun association =>
      ⟨fun member => priced_mem (fun item => (same_associations_facts item).mp) member,
       fun member => priced_mem (fun item => (same_associations_facts item).mpr) member⟩) (fun _ => Iff.rfl) _

/-- In isolation, adding digit facts can only increase the price of a fixed read
at a common recognition law. -/
theorem facts_read_price (law : Overlap.Law) (observed : Observation limits)
    (selected : Consequence limits) :
    law.price (responseProfile (mastered .direct) observed selected) ≤
      law.price (responseProfile (mastered .facts) observed selected) := by
  classical
  exact law.monotone (Overlap.profile_monotone (priced_mem direct_associations_in_facts) _ _)

private theorem no_terminal_lookup {table : Table limits} {tail : Term limits}
    {cue : Observation limits} {response : Consequence limits}
    (nonterminal : tail ≠ .stop) (known : (cue, response) ∈ casesAt (.inferAt table tail)) :
    response.responseKey ≠ .deposit pairPort 0 .stop := by
  simp only [casesAt] at known
  split at known
  · simp at known
  · obtain ⟨row, _, entry⟩ := List.mem_filterMap.mp known
    cases resolved : answer table row.2 with
    | none => simp [resolved] at entry
    | some value =>
      have same : Consequence.deposit table.target value tail = response := by
        simpa [resolved] using congrArg (Option.map Prod.snd) entry
      subst response
      cases tail <;> simp [Consequence.responseKey, Term.responseKey] at nonterminal ⊢

private theorem no_terminal_in_direct {cue : Observation limits} {response : Consequence limits}
    (known : (cue, response) ∈ (mastered .direct).associations) :
    response.responseKey ≠ .deposit pairPort 0 .stop := by
  change (cue, response) ∈ (instructions sweepTerm).flatMap casesAt ++ [] at known
  simp only [List.append_nil] at known
  obtain ⟨term, instruction, learned⟩ := List.mem_flatMap.mp known
  simp only [sweepTerm, Term.ofCode, program, column, finishColumn, Term.splice, instructions,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at instruction
  rcases instruction with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨value, _, entry⟩ := List.mem_map.mp learned
    have same := congrArg (fun entry : Association => entry.2.responseKey) entry
    intro bad
    rw [bad] at same
    simp only [sweepCase] at same
    split at same <;> cases same
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · simp [casesAt] at learned
  · simp [casesAt] at learned
  · simp [casesAt] at learned

private abbrev zeroBoard := displayRows [(0, 0)]
private abbrev zeroObservation : Observation limits := [(leftPort, some 0), (rightPort, some 0)]

private theorem terminal_is_learned :
    (zeroObservation, Consequence.deposit pairPort 0 .stop) ∈
      (mastered .facts).associations := by
  change _ ∈ (instructions factTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨factTerm, List.mem_cons_self, ?_⟩
  change _ ∈ casesAt (.inferAt pairTable .stop)
  rw [casesAt, ite_eq_right (by decide : ¬ pairTable.inputs.isEmpty = true)]
  apply List.mem_filterMap.mpr
  refine ⟨(0, [0, 0]), pair_mem.mpr ⟨0, 0, rfl⟩, ?_⟩
  rw [show answer pairTable [0, 0] = some 0 by decide +kernel]
  rfl

/-- On the zero worksheet, the standing entry takes the sweep guard and then
pays to read exactly the two digit operands. -/
theorem zero_worksheet_sum_read (plan : Plan) :
    let memory := (mastered plan)
    let stack := [Frame.sweep hasColumn columnTerm (.stop : Term limits)]
    let sumState : State limits := ⟨zeroBoard, .enter columnTerm, stack⟩
    ∃ guardInterval sumInterval next,
      Step memory (State.start sweepTerm zeroBoard) guardInterval sumState ∧
      Step memory sumState sumInterval next ∧
      sumInterval.recognition = some (responseProfile memory
        (operandFacts pairTable zeroBoard)
        (lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard)) := by
  let memory := (mastered plan)
  let stack := [Frame.sweep hasColumn columnTerm (.stop : Term limits)]
  let result := lookupResult memory pairTable (Term.ofCode finishColumn) zeroBoard stack
  exact ⟨_, result.1, result.2, Step.sweep zeroBoard [] hasColumn columnTerm .stop,
    Step.lookup zeroBoard stack pairTable (Term.ofCode finishColumn), rfl⟩

/-- For 0 + 0 the first sum lookup has an extra compatible response when
standalone facts were studied. The rival deposits the same glyph and then stops.
The sweep's lookup deposits it and continues the column. -/
theorem facts_add_a_compatible_rival :
    let observed := operandFacts pairTable zeroBoard
    let selected := lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard
    (responseProfile (mastered .direct) observed selected).compatibleRivals <
      (responseProfile (mastered .facts) observed selected).compatibleRivals := by
  classical
  let observed := operandFacts pairTable zeroBoard
  let selected := lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard
  let rival : Consequence limits := .deposit pairPort 0 .stop
  let direct := Overlap.mapResponses Consequence.responseKey (mastered .direct).associations
  let facts := Overlap.mapResponses Consequence.responseKey (mastered .facts).associations
  have distinct : rival ≠ selected.responseKey := by
    have resolved : selected = .deposit pairPort 0 (Term.ofCode finishColumn) := by
      have readAnswer : (pairTable.inputs.mapM (sample zeroBoard)).bind (answer pairTable) = some 0 := by
        decide +kernel
      simp [selected, lookupResponse, readAnswer, show pairTable.target = pairPort from rfl]
    rw [resolved]
    simp [rival, Consequence.responseKey, Term.ofCode, finishColumn, Term.splice, Term.responseKey]
  have sameRead : observed = zeroObservation := rfl
  have familiar : rival ∈ Overlap.compatibleResponses facts observed selected.responseKey := by
    apply Overlap.mem_compatibleResponses.mpr
    refine ⟨distinct, observed, ?_, ?_, ?_⟩
    · rw [sameRead]
      exact List.mem_map.mpr ⟨(zeroObservation, rival), terminal_is_learned, rfl⟩
    · exact ⟨(leftPort, some 0), by rw [sameRead]; simp, by rw [sameRead]; simp⟩
    · rw [sameRead]
      simp [Overlap.Compatible, zeroObservation, leftPort, rightPort]
  have fresh : rival ∉ Overlap.compatibleResponses direct observed selected.responseKey := by
    intro member
    obtain ⟨_, cue, acquired, _, _⟩ := Overlap.mem_compatibleResponses.mp member
    obtain ⟨⟨_, source⟩, known, eq⟩ := List.mem_map.mp acquired
    obtain ⟨rfl, same⟩ := Prod.mk.inj eq
    exact no_terminal_in_direct known same
  have included :
      rival :: Overlap.compatibleResponses direct observed selected.responseKey ⊆
        Overlap.compatibleResponses facts observed selected.responseKey := by
    intro response present
    rcases List.mem_cons.mp present with rfl | alternative
    · exact familiar
    · obtain ⟨different, cue, learned, shared, compatible⟩ := Overlap.mem_compatibleResponses.mp alternative
      exact Overlap.mem_compatibleResponses.mpr
        ⟨different, cue, priced_mem direct_associations_in_facts learned, shared, compatible⟩
  have nodup := List.nodup_cons.mpr ⟨fresh, Overlap.compatibleResponses_nodup direct observed selected.responseKey⟩
  change (Overlap.profile direct observed selected.responseKey).compatibleRivals <
    (Overlap.profile facts observed selected.responseKey).compatibleRivals
  simpa only [Overlap.profile_compatibleRivals, List.length_cons, Nat.succ_le_iff] using
    nodup.length_le_of_subset included

private def physicalBill (trace : List (Nat × Nat × Nat)) : Effort :=
  ⟨(trace.map (fun interval => weights.tick * interval.1)).sum,
    trace.foldr (fun interval peak => max (weights.slot * interval.2.1) peak) 0,
    (trace.map (fun interval => interval.2.2)).sum⟩

private theorem zero_bill (trace : Ink.Control.Trace) :
    charge weights Overlap.zeroLaw trace = physicalBill (trace.map Interval.physicalCharges) := by
  unfold charge physicalBill
  simp only [List.map_map, List.foldr_map, Interval.physicalCharges]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro interval _
  cases interval.recognition <;> rfl

/-- On every input all four standing entries have exactly the same execution
charge when the shared price of recognition is zero. The statement concerns
actual submissions, including the physical slots and marks. -/
theorem common_execution_at_zero_law (input : Nat × Nat) :
    ∃ execution : Effort, ∀ plan, ∃ output trace,
      Submitted (mastered plan) (display input) trace output ∧
      charge weights Overlap.zeroLaw trace = execution ∧
      Guarantees weights Overlap.zeroLaw (mastered plan) (display input)
        (fun board cost => readout board = some (input.1 + input.2) ∧ cost = execution) := by
  obtain ⟨output, sourceTrace, evaluated, answer⟩ := solves_addition input
  refine ⟨physicalBill (sourceTrace.map (sourceCharges 0)), ?_⟩
  intro plan
  obtain ⟨trace, path, physical⟩ := ofCode_execution evaluated (mastered plan) []
  have paid := (zero_bill trace).trans (congrArg physicalBill physical)
  refine ⟨output, trace, ⟨sweepTerm, entry_learned plan, rfl, path.run⟩, paid, ?_, ?_⟩
  · exact ⟨sweepTerm, entry_learned plan, rfl, path.finishes (.submit output)⟩
  · rintro other board ⟨entry, _, linked, ran⟩
    have same : entry = sweepTerm := (Option.some.inj linked).symm
    subst entry
    obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
    exact ⟨answer, paid⟩

end Grade4.InkStandingAddition
