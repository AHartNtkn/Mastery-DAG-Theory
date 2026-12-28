import InkDAGPercolation
import InkInvestmentBound

/-! One prerequisite that helps its target and one that does not. -/

set_option autoImplicit false

namespace Ink.Control.Study.Example

open SkillModel Contracts

private def limits : Limits := ⟨1, 1, 1⟩
private def origin : Offset limits := ⟨(0, 0), by decide⟩
private def sensor : Sensor limits := .occupied origin
private def east : UnitStep := ⟨(1, 0), by decide⟩
private def source : Ink.Code limits := .require sensor .stop
private def learnedCheck : Term limits := Term.ofCode source
private def moveEast : Term limits := .move east .stop
private def checkedMove : Term limits := Term.splice source moveEast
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

private theorem only_cover {prior entry : Term limits} (distinct : entry ≠ prior) :
    Cover (twoTermOrganization prior entry distinct true) prior entry :=
  ⟨⟨rfl, rfl, rfl⟩, fun ⟨_, first, second⟩ => distinct (first.2.2.symm.trans second.2.1)⟩

private theorem move_ne_check : checkedMove ≠ learnedCheck := by
  intro same
  cases (Term.occupied.inj same).2

/-- The checked move, with the check as an optional prerequisite. -/
def moveOrganization (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization learnedCheck checkedMove move_ne_check hasPrerequisite

/-- Without the check, the test and the move are two new steps. -/
theorem cold_move_effort :
    LearnsAt [] checkedMove 2 ∧ ∀ effort, LearnsAt [] checkedMove effort → 2 ≤ effort :=
  ⟨⟨written checkedMove, .occupied (by simp [checkedMove, Term.splice, source, Term.require, sensor]) (.move (by simp [checkedMove, Term.splice, source, Term.require, sensor, moveEast]) .stop), rfl⟩,
    fun _ learns => learns.floor noShortcut_nil [] List.nodup_nil (by simp) _
      (by simp [checkedMove, Term.splice, source, Term.require, sensor, moveEast]) (List.Subset.refl (written checkedMove))⟩

private def lookEast : Ink.Code limits := .require sensor (.move east .stop)
private def twoChecks : Term limits := Term.splice lookEast (.sweep sensor (Term.ofCode lookEast) .stop)

/-- A mastered skill is one step wherever it is used, so it lightens whatever uses it twice. -/
theorem mastered_skill_is_one_step :
    LearnsAt [Term.ofCode lookEast] twoChecks 3 ∧ ∀ effort, LearnsAt [] twoChecks effort → 5 ≤ effort :=
  ⟨⟨[.next twoChecks, .next (.sweep sensor (Term.ofCode lookEast) .stop), .next (Term.ofCode lookEast)],
      .reuse (by simp [twoChecks]) List.mem_cons_self
        (.sweep (by simp) (.reuse (rest := .stop) (by simp [Term.ofCode]) List.mem_cons_self .stop) .stop), rfl⟩,
    fun _ learns => learns.floor noShortcut_nil [] List.nodup_nil (by simp) _
      (by simp [twoChecks, lookEast, Term.ofCode, Term.splice, Term.require, sensor]) (List.Subset.refl (written twoChecks))⟩

private def threeEast : Ink.Code limits := .move east (.move east (.move east .stop))
private def blank : Sample (sensorField sensor) := ⟨[none], rfl⟩
private def inked : Sample (sensorField sensor) := ⟨[some ⟨0, by decide⟩], rfl⟩

/-- Go three steps east, but first check again when the cell has ink. -/
private def rejoining : Term limits :=
  .branch (sensorField sensor) ⟨[blank, inked], by
      simp only [List.pairwise_cons, List.mem_singleton, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true, forall_eq]
      exact List.Lex.rel (by simp)⟩
    fun entry => if entry.val.val = [none] then Term.ofCode threeEast else .occupied origin (Term.ofCode threeEast)

/-- Two ways that come together again are learned once from there on: two cases, the extra check on one
of them, and the three steps that they share. -/
theorem shared_steps_count_once : LearnsAt [] rejoining 6 := by
  let onward := written (Term.ofCode threeEast)
  have goes {new : List (NewStep limits)} (told : onward ⊆ new) : Learns [] new (Term.ofCode threeEast) :=
    Learns.splice threeEast .stop told (by simp [recollections, Term.ofCode, Term.splice, threeEast, instructions])
  refine ⟨.case rejoining blank.facts :: .case rejoining inked.facts ::
    .next (.occupied origin (Term.ofCode threeEast)) :: onward, ?_, rfl⟩
  refine .branch (.inl (by decide)) (fun none => by cases none) (fun entry member => ?_) fun entry => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · split
    · exact goes fun _ member => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
    · exact .occupied (by simp) (goes fun _ member =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))

private theorem twoChecks_ne : twoChecks ≠ Term.ofCode lookEast := by
  intro same
  cases (Term.move.inj (Term.occupied.inj same).2).2

/-- Two uses of a check, with the check as an optional prerequisite. -/
def checksOrganization (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization (Term.ofCode lookEast) twoChecks twoChecks_ne hasPrerequisite

private theorem check_eases {others : List (Term limits)} (none : others = []) :
    DAG.Eases others (Term.ofCode lookEast) twoChecks := by
  subst none
  exact ⟨3, mastered_skill_is_one_step.1,
    fun _ learns => Nat.lt_of_lt_of_le (by decide) (mastered_skill_is_one_step.2 _ learns)⟩

/-- The prerequisite is justified, and removing it costs effort. -/
theorem check_edge_is_kept :
    DAG.Justified (checksOrganization true) ∧
    ∀ learning, DAG.Prepares
        (DAG.deleteCover (checksOrganization true) (Term.ofCode lookEast) twoChecks (only_cover twoChecks_ne))
        learning →
      ∃ better, DAG.Prepares (checksOrganization true) better ∧ better.le learning ∧
        better.total < learning.total := by
  constructor
  · rintro _ _ ⟨⟨_, rfl, rfl⟩, _⟩
    exact ⟨[], check_eases rfl⟩
  · refine fun _ prepared => (check_eases ?_).deletion_costs _ prepared
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro prior acquired
    obtain ⟨before, different⟩ := (DAG.Organization.mem_otherAncestors _ _ _ _).mp acquired
    exact different before.2.1

private theorem east_ne_decline : moveEast ≠ .decline := by
  intro same
  cases same

/-- A step east, with immediate decline as an optional and pointless prerequisite. -/
def independentMove (hasPrerequisite : Bool) : DAG.Organization limits :=
  twoTermOrganization .decline moveEast east_ne_decline hasPrerequisite

/-- Learning to decline cannot help with a step east. -/
theorem decline_is_pointless : ¬ DAG.Beneficial .decline moveEast := by
  rintro ⟨others, effort, learns, cheaper⟩
  have less := cheaper 1 ⟨[.next moveEast], .move (by simp [moveEast]) .stop, rfl⟩
  have := learns.pos (by intro same; cases same)
  omega

/-- The pointless prerequisite can be dropped without loss, although keeping it would not show in
the comparison of total and greatest effort. -/
theorem pointless_edge_is_removable :
    DAG.NormalizationStep (independentMove true)
      (DAG.deleteCover (independentMove true) .decline moveEast (only_cover east_ne_decline)) ∧
    ¬ DAG.Justified (independentMove true) :=
  ⟨DAG.deleteCover_step _ (DAG.deleteCover_preserves_of_not_eases _ fun eases =>
      decline_is_pointless ⟨_, eases⟩),
    fun justified => decline_is_pointless (justified _ _ (only_cover east_ne_decline))⟩

/-- Memorizing takes one step for each distinct thing, and one for the place where it is recalled. -/
theorem recollection_effort (recollection : Recollection limits) (distinct : recollection.items.Nodup) :
    LearnsAt [] (.inferAt recollection .stop) (recollection.items.length + 1) ∧
      ∀ effort, LearnsAt [] (.inferAt recollection .stop) effort → recollection.items.length + 1 ≤ effort := by
  have single : things (.inferAt recollection .stop) = pairings recollection := by
    simp [things, recollections, instructions]
  refine ⟨?_, fun effort learns => ?_⟩
  · simpa [Term.ofCode, Term.splice, single, pairings] using LearnsAt.ofCode [] (.inferAt recollection .stop) _ (List.Subset.refl _)
  · have floor := learns.floor noShortcut_nil (pairings recollection)
      (List.nodup_iff_pairwise_ne.mpr (List.Pairwise.map _ (fun _ _ unequal same => unequal (Prod.mk.inj (Prod.mk.inj same).2).2)
        (List.nodup_iff_pairwise_ne.mp distinct)))
      (fun pairing member => ⟨recalls_iff.mpr (single ▸ member), by simp⟩) _ (by simp)
      (List.Subset.refl (written (.inferAt recollection .stop)))
    simpa [pairings] using floor

end Ink.Control.Study.Example
