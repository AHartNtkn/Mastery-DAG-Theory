import InkDirectStudy
import InkDAGNormalization
import InkInvestmentBound

/-! A paid standing entry, whole-prefix reuse, and prerequisite removal controls. -/

set_option autoImplicit false

namespace Ink.Control.Study.Example

open SkillModel Contracts

private def limits : Limits := ⟨1, 1, 1, 1⟩
private def unitPrices : Weights := ⟨1, 1, 1, 1, by decide⟩
private def origin : Offset limits := ⟨(0, 0), by decide⟩
private def sensor : Sensor limits := .occupied origin
private def east : UnitStep := ⟨(1, 0), by decide⟩
private def source : Ink.Code limits := .require sensor .stop
private def learnedCheck : Term limits := Term.ofCode source
private def moveEast : Term limits := .move east .stop
private def checkedMove : Term limits := Term.splice source moveEast
private def input : Board limits :=
  ⟨fun site => if site = (0, 0) then some ⟨0, by decide⟩ else none, (0, 0)⟩
private def output : Board limits := { input with pos := (1, 0) }

private theorem check_outline {before resulting : Memory limits} {scope : Scope limits} (mode : Mode) :
    Derives unitPrices before resulting mode scope learnedCheck
      2 (match mode with | .study => 2 | .physical => 1) := by
  cases mode <;> exact .occupied .stop

/-- The cold outline uses three work units for the test and move. -/
theorem cold_move {resulting : Memory limits} {scope : Scope limits} :
    Derives unitPrices empty resulting .study scope checkedMove 3 2 :=
  .occupied (.move .stop)

private theorem occupied_passes (rest : Term limits) :
    occupiedResponse origin rest input = enter rest := rfl

private theorem checkedMove_runs (memory : Memory limits) : Runs memory checkedMove input output true := by
  have test := Step.occupied (memory := memory) input [] origin moveEast
  rw [occupied_passes moveEast] at test
  exact ⟨_, .step test (.step (.move input [] east .stop) (.refl _))⟩

private def afterCheck : Memory limits := install empty learnedCheck
private def afterMove : Memory limits := install afterCheck checkedMove

/-- The actual learned check can be invoked on an occupied board. Reusing it
costs three units, including both test ticks. -/
theorem reused_move :
    Derives unitPrices afterCheck afterMove .study (Completed afterMove checkedMove) checkedMove 3 1 := by
  have reused := Derives.reuse (prices := unitPrices) (earlier := afterCheck) (resulting := afterMove)
    (source := source) (rest := moveEast)
    (scope := Completed afterMove checkedMove) (work := 1) (peak := 0)
    ⟨input, output, true, checkedMove_runs afterMove⟩ (by simp [afterCheck, install, learnedCheck])
    (check_outline .physical) (.move .stop)
  exact reused

private theorem fits (memory : Memory limits) {capacity : Nat} (enough : memory.addresses.length ≤ capacity) :
    Fits capacity memory := by
  classical
  let encode (address : {value // value ∈ memory.addresses}) : Fin capacity :=
    ⟨memory.addresses.idxOf address.val, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem address.property) enough⟩
  refine ⟨encode, ?_⟩
  intro address other equal
  apply Subtype.ext
  have atAddress := List.getElem_idxOf (List.idxOf_lt_length_of_mem address.property)
  have atOther := List.getElem_idxOf (List.idxOf_lt_length_of_mem other.property)
  have same := congrArg Fin.val equal
  simp only [encode] at same
  have position :
      (⟨_, List.idxOf_lt_length_of_mem address.property⟩ : Fin memory.addresses.length) =
      ⟨_, List.idxOf_lt_length_of_mem other.property⟩ :=
    Fin.ext same
  exact atAddress.symm.trans ((congrArg memory.addresses.get position).trans atOther)

private def repertoire : List (Term limits) := [learnedCheck, checkedMove]
private def ready : Memory limits := { afterMove with entry := some checkedMove }

private theorem new_move : checkedMove ∉ afterCheck.procedures := by
  simp only [afterCheck, install, empty, List.mem_singleton]
  intro same
  change Term.occupied origin moveEast = Term.occupied origin .stop at same
  have equalTail := congrArg (fun term : Term limits => match term with
    | .occupied _ rest => rest
    | _ => .stop) same
  change Term.move east .stop = Term.stop at equalTail
  cases equalTail

private theorem move_ne_check : checkedMove ≠ learnedCheck := by
  intro equal
  exact new_move (by simp [afterCheck, install, empty, equal])

private theorem move_ne_stop : moveEast ≠ .stop := by
  intro same
  cases same

private theorem check_weight : Installation.weight [learnedCheck] = 1 := by
  rw [Installation.weight_of_nodup_keys (by
    change [Installation.Key.occupied origin .stop].Nodup
    simp)]
  rfl

private theorem move_weight : Installation.weight [checkedMove] = 1 := by
  rw [Installation.weight_of_nodup_keys (by
    change [Installation.Key.occupied origin moveEast].Nodup
    simp)]
  rfl

private theorem pair_weight : Installation.weight [checkedMove, learnedCheck] = 2 := by
  rw [Installation.weight_of_nodup_keys (by
    change [Installation.Key.occupied origin moveEast, Installation.Key.occupied origin .stop].Nodup
    simp [move_ne_stop])]
  rfl

private theorem check_installation : installationIncrement unitPrices empty learnedCheck = 1 := by
  simp [installationIncrement, empty, install, check_weight, unitPrices]

private theorem move_installation : installationIncrement unitPrices afterCheck checkedMove = 1 := by
  simp [installationIncrement, afterCheck, empty, install, check_weight, pair_weight, unitPrices]

private theorem cold_move_installation : installationIncrement unitPrices empty checkedMove = 1 := by
  simp [installationIncrement, empty, install, move_weight, unitPrices]

/-- From empty mastery, acquire the check, reuse it in the move, and pay to
install the composed entry. The same fixed address capacity covers all three steps. -/
theorem acquire_and_link :
    ∃ capacity, Schedule unitPrices capacity (· ∈ repertoire) empty
      [.acquire learnedCheck, .acquire checkedMove, .link checkedMove] ready ⟨9, 2, 0, 0, 0⟩ := by
  let capacity := max afterCheck.addresses.length afterMove.addresses.length
  refine ⟨capacity, ?_⟩
  have first := Learns.acquire (prices := unitPrices) (capacity := capacity) (before := empty)
    (permits := (· ∈ repertoire)) (term := learnedCheck)
    (by simp [repertoire]) (by simp [empty])
    (fits afterCheck (Nat.le_max_left _ _)) (check_outline .study)
  have second := Learns.acquire (prices := unitPrices) (capacity := capacity) (before := afterCheck)
    (permits := (· ∈ repertoire)) (term := checkedMove)
    (by simp [repertoire]) new_move (fits afterMove (Nat.le_max_right _ _)) reused_move
  have link := Learns.link (prices := unitPrices) (capacity := capacity)
    (permits := (· ∈ repertoire)) (before := afterMove) (term := checkedMove)
    (by simp [afterMove, install]) (by simp [afterMove, afterCheck, install, empty])
  have schedule := Schedule.next first (.next second (.next link .done))
  simp only [check_installation, move_installation] at schedule
  exact schedule

/-- Acquiring both procedures alone does not authorize an assessment. -/
theorem no_assessment_before_link (law : Overlap.Law) :
    ¬ Guarantees unitPrices law afterMove input (fun _ _ => True) := by
  rintro ⟨⟨entry, _, linked, _⟩, _⟩
  simp [afterMove, afterCheck, install, empty] at linked

/-- The linked entry sends the cursor east on the occupied input. -/
theorem assessment_after_link (law : Overlap.Law) :
    Guarantees unitPrices law ready input (fun final _ => final = output) := by
  have movement : Finishes ready ⟨input, enter moveEast, []⟩ := by
    refine .advance ⟨_, _, Step.move input [] east .stop⟩ ?_
    intro interval next step
    cases step
    exact .submit output
  refine ⟨⟨checkedMove, by simp [ready, afterMove, install], rfl, ?_⟩, ?_⟩
  · refine .advance ⟨_, _, Step.occupied input [] origin moveEast⟩ ?_
    intro interval next step
    cases step
    simpa [Term.splice, occupied_passes, State.take, moveEast, enter] using movement
  · intro trace final submitted
    obtain ⟨entry, _, linked, run⟩ := submitted
    have selected : checkedMove = entry := Option.some.inj linked
    subst entry
    cases run with
    | step first remaining =>
      cases first
      simp only [Term.splice, occupied_passes] at remaining
      cases remaining with
      | step move returned =>
        cases move
        cases returned with
        | refl => rfl
        | step after _ => cases after

private theorem cold_check_bounds {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices empty resulting .study scope learnedCheck work peak) :
    2 ≤ work ∧ 2 ≤ peak := by
  generalize equation : learnedCheck = term at outline
  cases outline <;> try (cases equation; done)
  case occupied =>
    cases equation
    exact ⟨Nat.le_add_right _ _, Nat.le_max_left _ _⟩
  case reuse known _ _ _ =>
    simp [empty] at known

private theorem physical_check_work {earlier resulting : Memory limits} {scope : Scope limits}
    {work peak : Nat} (outline : Derives unitPrices earlier resulting .physical scope learnedCheck work peak) :
    2 ≤ work := by
  change Derives unitPrices earlier resulting .physical scope (Term.require sensor .stop) work peak at outline
  cases outline with
  | occupied _ => exact Nat.le_add_right _ _

private theorem prior_check_move_work {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices afterCheck resulting .study scope checkedMove work peak) :
    3 ≤ work := by
  generalize equation : checkedMove = term at outline
  cases outline <;> try (cases equation; done)
  case occupied tail =>
    cases equation
    have cost := tail.tick_le_work move_ne_stop
    exact Nat.add_le_add_left cost 2
  case reuse known _ sourceOutline tail =>
    have same : _ = learnedCheck := List.mem_singleton.mp known
    rw [same] at sourceOutline
    have tailActive := fun (stopped : _ = (Term.stop : Term limits)) =>
      move_ne_check ((equation.trans (congrArg _ stopped)).trans same)
    have sourceCost := physical_check_work sourceOutline
    have tailCost := tail.tick_le_work tailActive
    exact Nat.add_le_add sourceCost tailCost

private theorem two_acquisitions_bounds {capacity : Nat} {memory : Memory limits}
    {preparation : SkillCost}
    (route : Schedule unitPrices capacity (· ∈ repertoire) empty
      [.acquire learnedCheck, .acquire checkedMove, .link checkedMove] memory preparation) :
    memory = ready ∧ 9 ≤ preparation.investment ∧ 2 ≤ preparation.peak := by
  cases route
  rename_i acquireCheck route
  cases acquireCheck
  rename_i checkOutline
  cases route
  rename_i acquireMove route
  cases acquireMove
  rename_i moveOutline
  cases route
  rename_i link route
  cases link
  cases route
  obtain ⟨checkWork, checkPeak⟩ := cold_check_bounds checkOutline
  have moveWork := prior_check_move_work moveOutline
  refine ⟨rfl, ?_, ?_⟩
  · simp only [linkCharge, SkillCost.studyCharge, SkillCost.add, SkillCost.zero]
    rw [check_installation, show install empty learnedCheck = afterCheck from rfl, move_installation]
    change 9 ≤ _ + 1 + (_ + 1 + 2)
    omega
  · exact Nat.le_trans checkPeak (Nat.le_max_left _ _)

private def moveTask (_ : Unit) : Task Unit (Board limits) :=
  ⟨⟨()⟩, fun _ board => board = output, fun _ => ⟨output, rfl⟩⟩

private noncomputable def family (tag : Unit) : Representation (moveTask tag) (Board limits) (Board limits) :=
  .ofDisplay (moveTask tag) (fun _ => input) (fun {_ _} _ => Subsingleton.elim _ _) some

private theorem baseline_solves (law : Overlap.Law) : Solves family unitPrices law ready := by
  intro tag display
  have equal : display.val = input := by
    obtain ⟨_, equal⟩ := display.property
    exact equal.symm
  have correct := assessment_after_link law
  rw [equal]
  exact ⟨correct.1, fun trace final submitted => ⟨final, rfl, correct.2 trace final submitted⟩⟩

private theorem actual_request : Nonempty (Σ tag, (family tag).ValidDisplay) :=
  ⟨⟨(), ⟨input, ⟨(), rfl⟩⟩⟩⟩

/-- Every legal derivation of the two acquisitions followed by a link costs
more than direct study and linking, which use six work units at peak two. -/
theorem direct_move_improves_preparation (law : Overlap.Law)
    {capacity : Nat} {memory : Memory limits} {preparation : SkillCost}
    (route : Schedule unitPrices capacity (· ∈ repertoire) empty
      [.acquire learnedCheck, .acquire checkedMove, .link checkedMove] memory preparation) :
    let directMemory : Memory limits := ⟨[checkedMove], some checkedMove⟩
    let directCosts := checks family unitPrices law directMemory ⟨6, 2, 0, 0, 0⟩
    let baselineCosts := checks family unitPrices law memory preparation
    Catalog.Feasible family unitPrices law capacity repertoire directCosts ∧
    Order.Includes (Order.Hull CheckLe baselineCosts) directCosts ∧
    ¬ Order.Includes (Order.Hull CheckLe directCosts) baselineCosts := by
  obtain ⟨rfl, investment, peak⟩ := two_acquisitions_bounds route
  have cheaper : 6 < preparation.investment := Nat.lt_of_lt_of_le (by decide : 6 < 9) investment
  have compared := strict_direct_study family route rfl (show checkedMove.Standalone from True.intro)
    cold_move (baseline_solves law) actual_request (by rw [cold_move_installation]; exact cheaper) peak
  have result := compared.2
  simp only [cold_move_installation] at result
  exact result

private def twoTermOrganization (prior entry : Term limits) (distinct : entry ≠ prior)
    (hasPrerequisite : Bool) : DAG.Organization limits where
  dag :=
    { vertices := [entry, prior]
      nodup := by simp [distinct]
      before := fun first second => hasPrerequisite = true ∧ first = prior ∧ second = entry
      ends := by
        rintro _ _ ⟨_, rfl, rfl⟩
        simp
      irrefl := by
        rintro _ ⟨_, first, second⟩
        exact distinct (second.symm.trans first)
      trans := by
        rintro _ _ _ ⟨_, _, second⟩ ⟨_, first, _⟩
        exact (distinct (second.symm.trans first)).elim }
  entry := entry

private def moveOrganization (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization learnedCheck checkedMove move_ne_check hasPrerequisite

private noncomputable def moveCapacity : Nat := ready.addresses.length

private theorem no_move_ancestors (term : Term limits) :
    (moveOrganization false).ancestors term = empty := by
  have rejected (prior : Term limits) :
      @decide _ (Classical.propDecidable ((moveOrganization false).dag.before prior term)) = false :=
    @decide_eq_false _ (Classical.propDecidable _) (fun before => Bool.noConfusion before.1)
  simp [DAG.Organization.ancestors, empty, rejected]

private theorem check_has_no_ancestors :
    (moveOrganization true).ancestors learnedCheck = empty := by
  have rejected (prior : Term limits) :
      @decide _ (Classical.propDecidable ((moveOrganization true).dag.before prior learnedCheck)) = false :=
    @decide_eq_false _ (Classical.propDecidable _) (fun before => move_ne_check before.2.2.symm)
  simp [DAG.Organization.ancestors, empty, rejected]

private theorem move_has_check_ancestor :
    (moveOrganization true).ancestors checkedMove = afterCheck := by
  have excluded :
      @decide _ (Classical.propDecidable ((moveOrganization true).dag.before checkedMove checkedMove)) = false :=
    @decide_eq_false _ (Classical.propDecidable _) (fun before => move_ne_check before.2.1)
  have included :
      @decide _ (Classical.propDecidable ((moveOrganization true).dag.before learnedCheck checkedMove)) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨rfl, rfl, rfl⟩
  change (⟨[checkedMove, learnedCheck].filter
    (fun prior => @decide _ (Classical.propDecidable ((moveOrganization true).dag.before prior checkedMove))),
    none⟩ : Memory limits) = ⟨[learnedCheck], none⟩
  simp [excluded, included]

open Classical in
private noncomputable def moveEffort (hasPrerequisite : Bool) (term : Term limits) : Effort :=
  if term = checkedMove then
    if hasPrerequisite then ⟨3, 1, 0⟩ else ⟨3, 2, 0⟩
  else ⟨2, 2, 0⟩

private theorem move_DAG_prepares (hasPrerequisite : Bool) :
    DAG.Prepares unitPrices moveCapacity (moveOrganization hasPrerequisite)
      ⟨9, 2, 0, 0, 0⟩ := by
  refine ⟨List.mem_cons_self, fits ready (Nat.le_refl _), moveEffort hasPrerequisite, ?_, ?_⟩
  · intro term member
    change term ∈ [checkedMove, learnedCheck] at member
    rcases List.mem_cons.mp member with rfl | member
    · cases hasPrerequisite
      · simp only [no_move_ancestors, moveEffort, Bool.false_eq_true, ite_false]
        exact cold_move
      · simp only [move_has_check_ancestor, moveEffort]
        exact reused_move
    · obtain rfl := List.mem_singleton.mp member
      cases hasPrerequisite
      · simp only [no_move_ancestors, moveEffort, ite_eq_right (Ne.symm move_ne_check)]
        exact check_outline .study
      · simp only [check_has_no_ancestors, moveEffort, ite_eq_right (Ne.symm move_ne_check)]
        exact check_outline .study
  · change _ = [checkedMove, learnedCheck].foldr
      (fun term total => (SkillCost.studyCharge (moveEffort hasPrerequisite term)).add total)
      ((linkCharge unitPrices).add (Installation.charge unitPrices [checkedMove, learnedCheck]))
    cases hasPrerequisite <;>
      simp [moveEffort, Ne.symm move_ne_check, linkCharge, SkillCost.studyCharge, SkillCost.add,
        Installation.charge, pair_weight, unitPrices]

private theorem cold_move_work {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices empty resulting .study scope checkedMove work peak) : 3 ≤ work := by
  generalize equation : checkedMove = term at outline
  cases outline <;> try (cases equation; done)
  case occupied tail =>
    cases equation
    exact Nat.add_le_add_left (tail.tick_le_work move_ne_stop) 2
  case reuse known _ _ _ => simp [empty] at known

private theorem move_cost_bound {edge : Bool} {cost : SkillCost}
    (prepares : DAG.Prepares unitPrices moveCapacity (moveOrganization edge) cost) :
    SkillCost.le ⟨9, 2, 0, 0, 0⟩ cost := by
  obtain ⟨_, _, effort, derives, rfl⟩ := prepares
  have check := derives learnedCheck (List.mem_cons_of_mem _ List.mem_cons_self)
  have move := derives checkedMove List.mem_cons_self
  have checkBounds : 2 ≤ (effort learnedCheck).work ∧ 2 ≤ (effort learnedCheck).live := by
    cases edge
    · rw [no_move_ancestors] at check
      exact cold_check_bounds check
    · rw [check_has_no_ancestors] at check
      exact cold_check_bounds check
  have moveWork : 3 ≤ (effort checkedMove).work := by
    cases edge
    · rw [no_move_ancestors] at move
      exact cold_move_work move
    · rw [move_has_check_ancestor] at move
      exact prior_check_move_work move
  change SkillCost.le _ ((SkillCost.studyCharge (effort checkedMove)).add
    ((SkillCost.studyCharge (effort learnedCheck)).add
      ((linkCharge unitPrices).add (Installation.charge unitPrices [checkedMove, learnedCheck]))))
  simp [SkillCost.le, SkillCost.add, SkillCost.studyCharge, linkCharge, Installation.charge,
    pair_weight, unitPrices]
  omega

/-- The edge lowers the checked move's local focus. Both complete preparations
pay for the same decisions and reach peak two, with minimum investment nine. -/
theorem move_dag_costs (law : Overlap.Law) (edge : Bool) :
    DAG.Feasible family unitPrices law moveCapacity (moveOrganization edge)
      (checks family unitPrices law ready ⟨9, 2, 0, 0, 0⟩) ∧
    ∀ cost, DAG.Prepares unitPrices moveCapacity (moveOrganization edge) cost →
      SkillCost.le ⟨9, 2, 0, 0, 0⟩ cost :=
  ⟨⟨_, move_DAG_prepares edge, baseline_solves law, rfl⟩, fun _ prepares => move_cost_bound prepares⟩

/-- Either prerequisite choice covers every feasible footprint of the other at unit prices. -/
theorem move_dags_equivalent (law : Overlap.Law) (candidate baseline : Bool) :
    DAG.DominatesAt family family unitPrices law moveCapacity
      (moveOrganization candidate) (moveOrganization baseline) := by
  rintro _ ⟨cost, prepared, _, rfl⟩
  refine ⟨_, (move_dag_costs law candidate).1, ?_⟩
  rintro ⟨⟨tag, input⟩, actual⟩ ⟨display, trace, output, rfl, submitted, rfl⟩
  let execution := charge unitPrices law trace
  let upper : Check (fun _ : Unit => Unit) := ⟨⟨tag, (family tag).abstractInput display⟩,
    cost.add ⟨0, 0, execution.work, execution.live, execution.marks⟩⟩
  exact ⟨upper, ⟨display, trace, output, rfl, submitted, rfl⟩, rfl,
    SkillCost.orderedCost.add_le_add (move_cost_bound prepared) (SkillCost.orderedCost.le_refl _)⟩

private def independentMove (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization .decline moveEast (by intro equal; cases equal) hasPrerequisite

private theorem no_decline_source (source : Code limits) : Term.ofCode source ≠ .decline := by
  cases source with
  | require sensor rest => cases sensor <;> intro equal <;> cases equal
  | _ => intro equal; cases equal

private theorem east_outline_cost {prices : Weights} {earlier resulting : Memory limits}
    {scope : Scope limits} {work peak : Nat}
    (inert : ∀ source, Term.ofCode source ∉ earlier.procedures) :
    Derives prices earlier resulting .study scope moveEast work peak ↔ work = prices.tick ∧ peak = 0 := by
  constructor
  · intro derives
    generalize equal : moveEast = term at derives
    cases derives <;> try (cases equal; done)
    case move tail =>
      cases equal
      generalize stopEqual : (Term.stop : Term limits) = term at tail
      cases tail <;> try (cases stopEqual; done)
      case stop => exact ⟨by simp [Ink.walk], rfl⟩
      case reuse known _ _ _ => exact (inert _ known).elim
    case reuse known _ _ _ => exact (inert _ known).elim
  · rintro ⟨rfl, rfl⟩
    simpa [Ink.walk, moveEast] using (Derives.move (prices := prices) (earlier := earlier)
      (resulting := resulting) (mode := .study) (scope := scope) (step := east) .stop)

private theorem decline_outline_cost {prices : Weights} {earlier resulting : Memory limits}
    {scope : Scope limits} {work peak : Nat}
    (inert : ∀ source, Term.ofCode source ∉ earlier.procedures) :
    Derives prices earlier resulting .study scope (.decline : Term limits) work peak ↔
      work = prices.tick ∧ peak = 0 := by
  constructor
  · intro derives
    generalize equal : (Term.decline : Term limits) = term at derives
    cases derives <;> try (cases equal; done)
    case decline => exact ⟨rfl, rfl⟩
    case reuse known _ _ _ => exact (inert _ known).elim
  · rintro ⟨rfl, rfl⟩
    exact .decline

private theorem independent_ancestors_inert (edge : Bool) (term : Term limits) (source : Code limits) :
    Term.ofCode source ∉ ((independentMove edge).ancestors term).procedures := by
  rw [DAG.Organization.mem_ancestors]
  exact fun before => no_decline_source source before.2.1

private theorem independent_study_cost (prices : Weights) (edge : Bool) {term : Term limits}
    (member : term ∈ (independentMove edge).dag.vertices) (effort : Effort) :
    let earlier := (independentMove edge).ancestors term
    let resulting := install earlier term
    Derives prices earlier resulting .study (Completed resulting term) term effort.work effort.live ↔
      effort.work = prices.tick ∧ effort.live = 0 := by
  change term ∈ [moveEast, .decline] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact east_outline_cost (independent_ancestors_inert edge moveEast)
  · obtain rfl := List.mem_singleton.mp member
    exact decline_outline_cost (independent_ancestors_inert edge .decline)

private theorem independent_preparation (prices : Weights) (capacity : Nat) (candidate baseline : Bool)
    {cost : SkillCost} (prepares : DAG.Prepares prices capacity (independentMove baseline) cost) :
    DAG.Prepares prices capacity (independentMove candidate) cost := by
  obtain ⟨entry, fits, effort, derives, charge⟩ := prepares
  exact ⟨entry, fits, effort, fun term member =>
    (independent_study_cost prices candidate member (effort term)).mpr
      ((independent_study_cost prices baseline member (effort term)).mp (derives term member)), charge⟩

private theorem independent_entry_solves (law : Overlap.Law) :
    Solves family unitPrices law (independentMove false).memory := by
  intro tag display
  obtain ⟨_, equal⟩ := display.property
  rw [← equal]
  refine ⟨⟨moveEast, List.mem_cons_self, rfl, ?_⟩, ?_⟩
  · refine .advance ⟨_, _, Step.move input [] east .stop⟩ ?_
    intro interval next step
    cases step
    exact .submit output
  · intro trace final submitted
    obtain ⟨entry, _, linked, run⟩ := submitted
    have selected : moveEast = entry := Option.some.inj linked
    subst entry
    cases run with
    | step first remaining =>
      cases first
      cases remaining with
      | refl => exact ⟨output, rfl, rfl⟩
      | step after _ => cases after

private theorem independent_entry_feasible (law : Overlap.Law) :
    let organization := independentMove false
    DAG.Feasible family unitPrices law organization.memory.addresses.length organization
      (checks family unitPrices law organization.memory ⟨4, 2, 0, 0, 0⟩) := by
  refine ⟨⟨4, 2, 0, 0, 0⟩, ⟨List.mem_cons_self, fits _ (Nat.le_refl _), fun _ => ⟨1, 0, 0⟩, ?_, ?_⟩,
    independent_entry_solves law, rfl⟩
  · intro term member
    exact (independent_study_cost unitPrices false member _).mpr ⟨rfl, rfl⟩
  · have noKeys : Installation.weight ([moveEast, .decline] : List (Term limits)) = 0 := by
      rw [Installation.weight_of_nodup_keys (by exact List.nodup_nil)]
      rfl
    change _ = [moveEast, .decline].foldr (fun _ total => (SkillCost.studyCharge ⟨1, 0, 0⟩).add total)
      ((linkCharge unitPrices).add (Installation.charge unitPrices [moveEast, .decline]))
    simp [linkCharge, Installation.charge, noKeys, SkillCost.studyCharge, SkillCost.add, unitPrices]

/-- A standing east move solves the task after removal of the requirement to
learn immediate decline first. The removal preserves every preparation budget. -/
theorem independent_move_normalizes (law : Overlap.Law) :
    let normalized := independentMove false
    DAG.NormalizationStep (independentMove true) normalized ∧
      DAG.Feasible family unitPrices law normalized.memory.addresses.length normalized
        (checks family unitPrices law normalized.memory ⟨4, 2, 0, 0, 0⟩) := by
  refine ⟨⟨⟨⟨rfl, fun {_ _} before => Bool.noConfusion before.1⟩, ?_⟩,
    ⟨.decline, moveEast, ⟨rfl, rfl, rfl⟩, fun before => Bool.noConfusion before.1⟩⟩,
    independent_entry_feasible law⟩
  intro prices capacity cost prepares
  exact ⟨cost, independent_preparation prices capacity false true prepares,
    SkillCost.orderedCost.le_refl cost⟩

end Ink.Control.Study.Example
