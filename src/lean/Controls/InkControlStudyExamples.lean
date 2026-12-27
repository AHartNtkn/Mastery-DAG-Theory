import InkDirectStudy
import InkDAG

/-! A paid standing entry and whole-prefix reuse in a one-glyph controller. -/

set_option autoImplicit false

namespace Ink.Control.Study.Example

open SkillModel Contracts

private def limits : Limits := ⟨1, 1, 1, 1⟩
private def unitPrices : Weights := ⟨1, 1, 1, 1, 1, by decide⟩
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

private theorem passing_arm (rest : Term limits) :
    distinctArms (passing sensor) (fun _ => rest) = [rest] := by
  rfl

private theorem unit_branch_demand (rest : Term limits) :
    branchDemand (.branch (sensorField sensor) (passing sensor) fun _ => rest) (passing sensor).samples.length = 1 := by
  rw [branchDemand, ite_eq_left ⟨sensor, rest, rfl⟩]

private theorem check_outline {before resulting : Memory limits} {scope : Scope limits} (mode : Mode) :
    Derives unitPrices before resulting mode scope learnedCheck
      (match mode with | .study => 3 | .physical => 2)
      (match mode with | .study => 2 | .physical => 1) := by
  have derive := Derives.branch (prices := unitPrices) (earlier := before) (resulting := resulting)
    (mode := mode) (scope := scope) (arms := fun _ : {observed // observed ∈ (passing sensor).samples} =>
      (Term.stop : Term limits)) (work := fun _ => 0) (peak := fun _ => 0)
    ((Or.inr ⟨sensor, .stop, rfl⟩) : BranchAllowed (sensorField sensor) (passing sensor) fun _ => .stop)
    (by
      intro arm member
      rw [passing_arm] at member
      rw [List.mem_singleton.mp member]
      exact .stop)
  change Derives unitPrices before resulting mode scope (Term.require sensor .stop) _ _ at derive
  rw [passing_arm, unit_branch_demand] at derive
  cases mode <;> exact derive

/-- The written cold derivation charges four units for the test and move. -/
theorem cold_move {resulting : Memory limits} {scope : Scope limits} :
    Derives unitPrices empty resulting .study scope checkedMove 4 2 := by
  have derive := Derives.branch (prices := unitPrices) (earlier := (empty : Memory limits))
    (resulting := resulting) (mode := .study) (scope := scope)
    (arms := fun _ : {observed // observed ∈ (passing sensor).samples} => moveEast)
    (work := fun _ => 1) (peak := fun _ => 0)
    ((Or.inr ⟨sensor, moveEast, rfl⟩) : BranchAllowed (sensorField sensor) (passing sensor) fun _ => moveEast)
    (by
      intro arm member
      rw [passing_arm] at member
      rw [List.mem_singleton.mp member]
      exact .move .stop)
  change Derives unitPrices empty resulting .study scope (Term.require sensor moveEast) _ _ at derive
  rw [passing_arm, unit_branch_demand] at derive
  exact derive

private theorem branch_passes (rest : Term limits) :
    branchResponse (sensorField sensor) (passing sensor) (fun _ => rest) input = enter rest := by
  have seen : (sensorField sensor).observe input ∈ (passing sensor).samples := by decide
  simp [branchResponse, seen]

private theorem checkedMove_runs (memory : Memory limits) : Runs memory checkedMove input output true := by
  have test := Step.branch (memory := memory) input [] (sensorField sensor) (passing sensor) (fun _ => moveEast)
  rw [branch_passes moveEast] at test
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
  have unequal : enter moveEast ≠ enter (.stop : Term limits) := by intro impossible; cases impossible
  have sameResponse : branchResponse (sensorField sensor) (passing sensor) (fun _ => moveEast) input =
      branchResponse (sensorField sensor) (passing sensor) (fun _ => .stop) input := by
    let response (term : Term limits) : Consequence limits :=
      match term with
      | .branch field cases arms => branchResponse field cases arms input
      | _ => .stuck
    exact congrArg response same
  exact unequal ((branch_passes moveEast).symm.trans (sameResponse.trans (branch_passes .stop)))

/-- From empty mastery, acquire the check, reuse it in the move, and pay to
install the composed entry. The same fixed address capacity covers all three steps. -/
theorem acquire_and_link :
    ∃ capacity, Schedule unitPrices capacity (· ∈ repertoire) empty
      [.acquire learnedCheck, .acquire checkedMove, .link checkedMove] ready ⟨8, 2, 0, 0, 0⟩ := by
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
  exact .next first (.next second (.next link .done))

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
  · refine .advance ⟨_, _, Step.branch input [] (sensorField sensor) (passing sensor) (fun _ => moveEast)⟩ ?_
    intro interval next step
    cases step
    simpa [Term.splice, branch_passes, State.take, moveEast, enter] using movement
  · intro trace final submitted
    obtain ⟨entry, _, linked, run⟩ := submitted
    have selected : checkedMove = entry := Option.some.inj linked
    subst entry
    cases run with
    | step first remaining =>
      cases first
      simp only [Term.splice, branch_passes] at remaining
      cases remaining with
      | step move returned =>
        cases move
        cases returned with
        | refl => rfl
        | step after _ => cases after

private theorem cold_check_bounds {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices empty resulting .study scope learnedCheck work peak) :
    3 ≤ work ∧ 2 ≤ peak := by
  generalize equation : learnedCheck = term at outline
  cases outline <;> try (cases equation; done)
  case branch =>
    cases equation
    rw [unit_branch_demand]
    exact ⟨Nat.le_add_right _ _, Nat.le_max_left _ _⟩
  case reuse known _ _ _ =>
    simp [empty] at known

private theorem physical_check_work {earlier resulting : Memory limits} {scope : Scope limits}
    {work peak : Nat} (outline : Derives unitPrices earlier resulting .physical scope learnedCheck work peak) :
    2 ≤ work := by
  change Derives unitPrices earlier resulting .physical scope (Term.require sensor .stop) work peak at outline
  cases outline with
  | branch _ _ => exact Nat.le_add_right _ _

private theorem prior_check_move_work {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices afterCheck resulting .study scope checkedMove work peak) :
    2 ≤ work := by
  generalize equation : checkedMove = term at outline
  cases outline <;> try (cases equation; done)
  case branch =>
    cases equation
    rw [unit_branch_demand]
    exact Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_right _ _)
  case reuse known _ sourceOutline _ =>
    have same : _ = learnedCheck := List.mem_singleton.mp known
    rw [same] at sourceOutline
    exact Nat.le_trans (physical_check_work sourceOutline) (Nat.le_add_right _ _)

private theorem two_acquisitions_bounds {capacity : Nat} {memory : Memory limits}
    {preparation : SkillCost}
    (route : Schedule unitPrices capacity (· ∈ repertoire) empty
      [.acquire learnedCheck, .acquire checkedMove, .link checkedMove] memory preparation) :
    memory = ready ∧ 7 ≤ preparation.investment ∧ 2 ≤ preparation.peak := by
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
  · simp [linkCharge, SkillCost.studyCharge, SkillCost.add, SkillCost.zero, unitPrices]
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
  have cheaper : 6 < preparation.investment := Nat.lt_of_lt_of_le (by decide : 6 < 7) investment
  have compared := strict_direct_study family route rfl (show checkedMove.Standalone from fun _ => True.intro)
    cold_move (baseline_solves law) actual_request cheaper peak
  exact compared.2

private theorem move_ne_check : checkedMove ≠ learnedCheck := by
  intro equal
  exact new_move (by simp [afterCheck, install, empty, equal])

private def moveOrganization (hasPrerequisite : Bool) : DAG.Organization limits where
  dag :=
    { vertices := ready.procedures
      nodup := by
        change [checkedMove, learnedCheck].Nodup
        simp [move_ne_check]
      before := fun first second => hasPrerequisite = true ∧ first = learnedCheck ∧ second = checkedMove
      ends := by
        rintro _ _ ⟨_, rfl, rfl⟩
        change learnedCheck ∈ [checkedMove, learnedCheck] ∧ checkedMove ∈ [checkedMove, learnedCheck]
        simp
      irrefl := by
        rintro _ ⟨_, check, move⟩
        exact move_ne_check (move.symm.trans check)
      trans := by
        rintro _ _ _ ⟨_, _, move⟩ ⟨_, check, _⟩
        exact (move_ne_check (move.symm.trans check)).elim }
  entry := checkedMove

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
    if hasPrerequisite then ⟨3, 1, 0⟩ else ⟨4, 2, 0⟩
  else ⟨3, 2, 0⟩

private theorem move_DAG_prepares (hasPrerequisite : Bool) :
    DAG.Prepares unitPrices moveCapacity (moveOrganization hasPrerequisite)
      (if hasPrerequisite then ⟨8, 2, 0, 0, 0⟩ else ⟨9, 2, 0, 0, 0⟩) := by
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
      (linkCharge unitPrices)
    cases hasPrerequisite <;>
      simp [moveEffort, Ne.symm move_ne_check, linkCharge, SkillCost.studyCharge, SkillCost.add, unitPrices]

private theorem cold_east_work {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices empty resulting .study scope moveEast work peak) : 1 ≤ work := by
  generalize equation : moveEast = term at outline
  cases outline <;> try (cases equation; done)
  case move => exact Nat.le_add_right _ _
  case reuse known _ _ _ => simp [empty] at known

private theorem cold_move_work {resulting : Memory limits} {scope : Scope limits} {work peak : Nat}
    (outline : Derives unitPrices empty resulting .study scope checkedMove work peak) : 4 ≤ work := by
  generalize equation : checkedMove = term at outline
  cases outline <;> try (cases equation; done)
  case branch selected prepared =>
    cases equation
    rw [unit_branch_demand, passing_arm]
    have moves := cold_east_work (prepared moveEast (passing_arm moveEast ▸ List.mem_cons_self))
    exact Nat.add_le_add_left moves 3
  case reuse known _ _ _ => simp [empty] at known

private theorem edgeless_cost_bound {cost : SkillCost}
    (prepares : DAG.Prepares unitPrices moveCapacity (moveOrganization false) cost) :
    SkillCost.le ⟨9, 2, 0, 0, 0⟩ cost := by
  obtain ⟨_, _, effort, derives, rfl⟩ := prepares
  have check := derives learnedCheck (List.mem_cons_of_mem _ List.mem_cons_self)
  have move := derives checkedMove List.mem_cons_self
  simp only [no_move_ancestors] at check move
  have checkWork := (cold_check_bounds check).1
  have moveWork := cold_move_work move
  change SkillCost.le _ ((SkillCost.studyCharge (effort checkedMove)).add
    ((SkillCost.studyCharge (effort learnedCheck)).add (linkCharge unitPrices)))
  simp [SkillCost.le, SkillCost.add, SkillCost.studyCharge, linkCharge, unitPrices]
  omega

private theorem edge_improves_checks (law : Overlap.Law) {cost : SkillCost}
    (prepares : DAG.Prepares unitPrices moveCapacity (moveOrganization false) cost) :
    let withEdge := checks family unitPrices law ready ⟨8, 2, 0, 0, 0⟩
    let withoutEdge := checks family unitPrices law ready cost
    Order.Includes (Order.Hull CheckLe withoutEdge) withEdge ∧
    ¬ Order.Includes (Order.Hull CheckLe withEdge) withoutEdge := by
  have lower := edgeless_cost_bound prepares
  exact strict_checks_of_lower_preparation family (baseline_solves law) actual_request
    ⟨Nat.le_trans (by decide : 8 ≤ 9) lower.1, lower.2⟩
    (Nat.lt_of_lt_of_le (by decide : 8 < 9) lower.1)

/-- Holding the two procedures and standing entry fixed, requiring the standalone
check before the checked move allows whole-prefix reuse. At unit prices this
strictly improves the DAG for every recognition law. -/
theorem prerequisite_improves_move_dag (law : Overlap.Law) :
    DAG.StrictlyDominatesAt family family unitPrices law moveCapacity
      (moveOrganization true) (moveOrganization false) := by
  have withEdge : DAG.Feasible family unitPrices law moveCapacity (moveOrganization true)
      (checks family unitPrices law ready ⟨8, 2, 0, 0, 0⟩) :=
    ⟨_, move_DAG_prepares true, baseline_solves law, rfl⟩
  constructor
  · rintro _ ⟨cost, preparation, _, rfl⟩
    exact ⟨_, withEdge, (edge_improves_checks law preparation).1⟩
  · intro reverse
    obtain ⟨_, ⟨cost, preparation, _, rfl⟩, covered⟩ := reverse _ withEdge
    exact (edge_improves_checks law preparation).2 covered

/-- Both prerequisite orders admit full accepted assessments at the same capacity.
The edge permits an investment of eight units, while nine is attainable and
necessary without the edge. Both witnesses use the same peak load. -/
theorem move_dag_costs (law : Overlap.Law) :
    DAG.Feasible family unitPrices law moveCapacity (moveOrganization true)
      (checks family unitPrices law ready ⟨8, 2, 0, 0, 0⟩) ∧
    DAG.Feasible family unitPrices law moveCapacity (moveOrganization false)
      (checks family unitPrices law ready ⟨9, 2, 0, 0, 0⟩) ∧
    ∀ cost, DAG.Prepares unitPrices moveCapacity (moveOrganization false) cost → 9 ≤ cost.investment :=
  ⟨⟨_, move_DAG_prepares true, baseline_solves law, rfl⟩,
    ⟨_, move_DAG_prepares false, baseline_solves law, rfl⟩, fun _ prepares => (edgeless_cost_bound prepares).1⟩

end Ink.Control.Study.Example
