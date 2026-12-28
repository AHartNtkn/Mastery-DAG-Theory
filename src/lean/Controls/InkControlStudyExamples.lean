import InkDAGPercolation

/-! One prerequisite that helps its target and one that does not. -/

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

/-- Learned alone, the checked move takes three ticks of practice and leaves the test to learn. -/
theorem cold_move {earlier resulting : Memory limits} {scope : Scope limits} :
    Derives unitPrices earlier resulting .study scope checkedMove [.occupied origin moveEast] 3 2 :=
  .occupied (.move .stop)

private theorem occupied_passes (rest : Term limits) :
    occupiedResponse origin rest input = enter rest := rfl

private theorem checkedMove_runs (memory : Memory limits) : Runs memory checkedMove input output true := by
  have test := Step.occupied (memory := memory) input [] origin moveEast
  rw [occupied_passes moveEast] at test
  exact ⟨_, .step test (.step (.move input [] east .stop) (.refl _))⟩

/-- A learner who has mastered the check can use it whole. The checked move still takes its three
ticks of practice and leaves nothing to learn. -/
theorem reused_move {earlier : Memory limits} (known : learnedCheck ∈ earlier.procedures) :
    Derives unitPrices earlier (install earlier checkedMove) .study
      (Completed (install earlier checkedMove) checkedMove) checkedMove [] 3 1 :=
  Derives.reuse (source := source) (rest := moveEast)
    ⟨input, output, true, checkedMove_runs _⟩ known (.occupied .stop) (.move .stop)

private def twoTermOrganization (prior entry : Term limits) (distinct : entry ≠ prior)
    (hasPrerequisite : Bool) : DAG.Organization limits where
  vertices := [entry, prior]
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
    exact (distinct (second.symm.trans first)).elim

private theorem ancestors_absent {prior entry : Term limits} (distinct : entry ≠ prior) (edge : Bool)
    (term : Term limits) (unhelped : edge = false ∨ term = prior) :
    ((twoTermOrganization prior entry distinct edge).ancestors term).procedures = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro item acquired
  obtain ⟨present, _, target⟩ := (DAG.Organization.mem_ancestors _ item term).mp acquired
  rcases unhelped with absent | same
  · exact Bool.noConfusion (absent.symm.trans present)
  · exact distinct (target.symm.trans same)

private theorem only_cover {prior entry : Term limits} (distinct : entry ≠ prior) :
    Cover (twoTermOrganization prior entry distinct true) prior entry :=
  ⟨⟨rfl, rfl, rfl⟩, fun ⟨_, first, second⟩ => distinct (first.2.2.symm.trans second.2.1)⟩

private theorem move_ne_check : checkedMove ≠ learnedCheck := by
  intro same
  cases (Term.occupied.inj same).2

/-- The checked move, with the check as an optional prerequisite. -/
def moveOrganization (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization learnedCheck checkedMove move_ne_check hasPrerequisite

/-- Without the check, learning the move takes its practice and one new decision. -/
theorem cold_move_effort {earlier : Memory limits} (none : earlier.procedures = []) :
    LearnsAt unitPrices earlier checkedMove 4 ∧
      ∀ effort, LearnsAt unitPrices earlier checkedMove effort → 4 ≤ effort := by
  refine (cold_move (earlier := earlier)).least_effort ?_ ?_ ?_
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · intro key member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, List.mem_cons_self, rfl⟩
  · simp [none]

/-- Mastering the check lowers the effort of learning the checked move from four to three. -/
theorem check_helps_the_move :
    DAG.Beneficial unitPrices (moveOrganization true) learnedCheck checkedMove := by
  have known : learnedCheck ∈ ((moveOrganization true).ancestors checkedMove).procedures :=
    (DAG.Organization.mem_ancestors _ _ _).mpr ⟨rfl, rfl, rfl⟩
  refine ⟨3, ⟨[], 3, 1, reused_move known, by simp [Installation.unmastered]⟩, fun other without => ?_⟩
  refine (cold_move_effort ?_).2 other without
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro prior acquired
  obtain ⟨before, different⟩ := (DAG.Organization.mem_otherAncestors _ _ _ _).mp acquired
  exact different before.2.1

/-- The prerequisite is justified, so it cannot be removed as redundant. Its removal costs effort
at the unit prices. -/
theorem check_edge_is_kept :
    DAG.Justified unitPrices (moveOrganization true) ∧
    ∀ capacity preparation, DAG.Prepares unitPrices capacity
        (DAG.deleteCover (moveOrganization true) learnedCheck checkedMove (only_cover move_ne_check))
        preparation →
      ∃ better, DAG.Prepares unitPrices capacity (moveOrganization true) better ∧
        SkillCost.le better preparation ∧ better.investment < preparation.investment := by
  refine ⟨?_, fun _ _ prepared => check_helps_the_move.deletion_costs _ prepared⟩
  rintro _ _ ⟨⟨_, rfl, rfl⟩, _⟩
  exact check_helps_the_move

private theorem east_ne_decline : moveEast ≠ .decline := by
  intro same
  cases same

/-- A step east, with immediate decline as an optional and pointless prerequisite. -/
def independentMove (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization .decline moveEast east_ne_decline hasPrerequisite

/-- Learning to decline cannot help with a step east, at any prices. -/
theorem decline_is_pointless (prices : Weights) :
    ¬ DAG.Beneficial prices (independentMove true) .decline moveEast := by
  rintro ⟨effort, learns, cheaper⟩
  obtain ⟨_, _, _, rfl⟩ := learnsAt_iff.mp learns
  obtain ⟨other, alone, within⟩ := (Derives.move (prices := prices) (mode := .study) (step := east)
    (earlier := (independentMove true).otherAncestors .decline moveEast) .stop).learnsAt_within
  have less := cheaper other alone
  simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at within
  exact absurd (Nat.lt_of_lt_of_le less within) (Nat.not_lt.mpr (Nat.le_add_right _ _))

/-- The pointless prerequisite can be dropped without loss, although keeping it would not show in
the comparison of total and greatest effort. -/
theorem pointless_edge_is_removable :
    DAG.NormalizationStep (independentMove true)
      (DAG.deleteCover (independentMove true) .decline moveEast (only_cover east_ne_decline)) ∧
    ¬ DAG.Justified unitPrices (independentMove true) :=
  ⟨DAG.deleteCover_step _ (DAG.deleteCover_preserves_of_not_beneficial _ decline_is_pointless),
    fun justified => decline_is_pointless _ (justified _ _ (only_cover east_ne_decline))⟩

/-- The effort of memorizing a table grows with its rows, although every row is learned under the
same momentary load. Splitting the table into steps lowers the greatest effort of a single skill. -/
theorem table_effort (prices : Weights) (table : Table limits) :
    let least := prices.tick * (table.inputs.length + 2) + prices.bind * max 1 table.rows.length
    LearnsAt prices empty (.inferAt table .stop) least ∧
      ∀ effort, LearnsAt prices empty (.inferAt table .stop) effort → least ≤ effort := by
  have found := (Derives.lookup (prices := prices) (earlier := empty) (mode := .study)
    (table := table) .stop).least_effort (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun _ member => List.mem_singleton.mp member ▸ ⟨_, List.mem_cons_self, rfl⟩) (by simp [empty])
  simpa [practiceTicks, decision, Installation.Key.weight] using found

end Ink.Control.Study.Example
