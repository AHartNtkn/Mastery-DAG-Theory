import InkLinkElimination
import InkDAG

/-! Lower bounds on which collections of acquired procedures can be afforded. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits}

/-- A derivation for any procedure other than `stop` charges at least one tick,
including when its outline reuses an intact prefix. -/
theorem Derives.tick_le_work {prices : Weights} {earlier resulting : Memory limits}
    {mode : Mode} {scope : Scope limits} {term : Term limits} {work peak : Nat}
    (study : Derives prices earlier resulting mode scope term work peak)
    (active : term ≠ .stop) : prices.tick ≤ work := by
  induction study with
  | stop => exact (active rfl).elim
  | decline => exact Nat.le_refl _
  | move => simp only [Ink.walk, Nat.mul_one]; exact Nat.le_add_right _ _
  | lookup => simp only [Ink.lookup, Nat.mul_add, Nat.mul_one]; omega
  | occupied => simp only [Nat.mul_succ, Nat.mul_zero]; omega
  | branch => simp only [Nat.mul_add, Nat.mul_one]; omega
  | sweep => simp only [Ink.test, Ink.resumeAt, Nat.reduceAdd, Nat.mul_succ, Nat.mul_zero]; omega
  | «recall» => simp only [Nat.mul_add, Nat.mul_one]; omega
  | call => simp only [Nat.mul_succ, Nat.mul_zero]; omega
  | @reuse _ source rest _ _ _ _ _ _ _ _ outline tail =>
    cases source with
    | stop => exact Nat.le_trans (tail active) (Nat.le_add_left _ _)
    | require sensor _ =>
      exact Nat.le_trans (outline (by cases sensor <;> simp [Term.ofCode, Term.splice, Term.require]))
        (Nat.le_add_right _ _)
    | move | inferAt | sweep =>
      exact Nat.le_trans (outline (by simp [Term.ofCode, Term.splice]))
        (Nat.le_add_right _ _)

open Classical in
/-- `isNonstopAcquisition` identifies steps acquiring a procedure other than `stop`. -/
noncomputable def StudyStep.isNonstopAcquisition : StudyStep limits → Bool
  | .acquire term => decide (term ≠ .stop)
  | .link _ => false

/-- Investment pays at least one tick per non-`stop` acquisition and one tick
plus a binding per link. -/
theorem Schedule.investment_ge_step_counts {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total) :
    prices.tick * (steps.countP StudyStep.isNonstopAcquisition + steps.countP StudyStep.isLink) +
      prices.bind * steps.countP StudyStep.isLink ≤ total.investment := by
  classical
  induction schedule with
  | done => simp [SkillCost.zero]
  | next change _ later =>
    cases change with
    | @acquire term _ _ _ _ _ study =>
      by_cases active : term ≠ .stop
      · have paid := study.tick_le_work active
        simp [StudyStep.isNonstopAcquisition, active, StudyStep.isLink, SkillCost.add,
          SkillCost.studyCharge, Nat.add_right_comm _ 1, Nat.mul_add] at later ⊢
        omega
      · simp [StudyStep.isNonstopAcquisition, active, StudyStep.isLink, SkillCost.add,
          SkillCost.studyCharge]
        exact Nat.le_trans later (Nat.le_add_left _ _)
    | link =>
      simp only [List.countP_cons, StudyStep.isNonstopAcquisition, StudyStep.isLink,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_assoc, Nat.mul_add, Nat.mul_one,
        SkillCost.add, linkCharge, SkillCost.studyCharge] at later ⊢
      omega

private theorem Schedule.procedure_count_bound {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total) :
    letI := Classical.propDecidable
    final.procedures.length ≤ before.procedures.length + steps.countP StudyStep.isNonstopAcquisition +
      if .stop ∈ before.procedures then 0 else 1 := by
  classical
  induction schedule with
  | done => simp
  | @next before _ _ _ _ _ _ change _ later =>
    cases change with
    | @acquire term _ _ _ fresh _ _ =>
      by_cases active : term ≠ .stop
      · by_cases known : Term.stop ∈ before.procedures <;>
          simp [install, StudyStep.isNonstopAcquisition, active, Ne.symm active,
            known] at later ⊢ <;> omega
      · have stopped : term = .stop := Classical.not_not.mp active
        subst term
        simp [install, StudyStep.isNonstopAcquisition, fresh] at later ⊢
        omega
    | link => simpa [List.countP_cons, StudyStep.isNonstopAcquisition] using later

/-- Fresh acquisition preserves distinctness of the list of procedures. -/
theorem Schedule.procedures_nodup {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total)
    (distinct : before.procedures.Nodup) : final.procedures.Nodup := by
  induction schedule with
  | done => exact distinct
  | next change _ later =>
    apply later
    cases change with
    | acquire _ fresh _ _ => exact List.nodup_cons.mpr ⟨fresh, distinct⟩
    | link => exact distinct

private theorem Schedule.link_count_pos {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {before final : Memory limits}
    {steps : List (StudyStep limits)} {total : SkillCost}
    (schedule : Schedule prices capacity permits before steps final total)
    (absent : before.entry = none) (entered : final.entry.isSome) :
    0 < steps.countP StudyStep.isLink := by
  induction schedule with
  | done => simp [absent] at entered
  | next change _ later =>
    cases change with
    | acquire => simpa [StudyStep.isLink] using later absent entered
    | link => simp [StudyStep.isLink]

/-- Starting from empty memory, the cost of a schedule admitting a submission
covers a tick for each distinct acquired procedure and at least one binding. -/
theorem Schedule.investment_ge_procedures {prices : Weights} {capacity : Nat}
    {permits : Term limits → Prop} {final : Memory limits}
    {steps : List (StudyStep limits)} {total : SkillCost}
    {input output : Board limits} {trace : Trace}
    (schedule : Schedule prices capacity permits empty steps final total)
    (submitted : Submitted final input trace output) :
    prices.tick * final.procedures.length + prices.bind ≤ total.investment := by
  obtain ⟨entry, _, linked, _⟩ := submitted
  have someLink := schedule.link_count_pos rfl (by simp [linked])
  have acquired : final.procedures.length ≤ steps.countP StudyStep.isNonstopAcquisition + 1 := by
    simpa [empty] using schedule.procedure_count_bound
  have tickBound := Nat.mul_le_mul_left prices.tick (show final.procedures.length ≤
    steps.countP StudyStep.isNonstopAcquisition + steps.countP StudyStep.isLink from by omega)
  have bindBound := Nat.mul_le_mul_left prices.bind (Nat.succ_le_of_lt someLink)
  rw [Nat.mul_one] at bindBound
  exact Nat.le_trans (Nat.add_le_add tickBound bindBound) schedule.investment_ge_step_counts

end Ink.Control.Study

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits}

open Classical in
private theorem investment_ge_distinct {prices : Weights} {terms : List (Term limits)}
    {effort : Term limits → Effort} (installation : SkillCost) (distinct : terms.Nodup)
    (activePaid : ∀ term ∈ terms, term ≠ .stop → prices.tick ≤ (effort term).work) :
    prices.tick * terms.length + prices.bind + (if Term.stop ∈ terms then 0 else prices.tick) ≤
      (terms.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
        ((linkCharge prices).add installation)).investment := by
  classical
  induction terms with
  | nil => simp [linkCharge, SkillCost.studyCharge, SkillCost.add]; omega
  | cons term terms remaining =>
    obtain ⟨fresh, noRepeats⟩ := List.nodup_cons.mp distinct
    have paid := remaining noRepeats (fun prior known => activePaid prior (List.mem_cons_of_mem _ known))
    by_cases noop : term = .stop
    · subst term
      simpa [fresh, SkillCost.add, SkillCost.studyCharge, Nat.mul_succ, Nat.add_right_comm] using
        Nat.le_trans paid (Nat.le_add_left _ (effort Term.stop).work)
    · have current := activePaid term List.mem_cons_self noop
      by_cases known : Term.stop ∈ terms <;>
        simp [SkillCost.add, SkillCost.studyCharge, Nat.mul_succ, Ne.symm noop, known] at paid ⊢ <;>
        omega

/-- A complete preparation covers a tick for every distinct DAG vertex and a
binding for the standing entry. The standing link supplies the tick if `stop`
is present as a vertex. -/
theorem Prepares.investment_ge_vertices {prices : Weights} {capacity : Nat}
    {organization : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation) :
    prices.tick * organization.dag.vertices.length + prices.bind ≤ preparation.investment := by
  obtain ⟨_, _, effort, study, rfl⟩ := prepared
  have paid := investment_ge_distinct (Installation.charge prices organization.dag.vertices)
    organization.dag.nodup (effort := effort)
    (fun term member active => (study term member).tick_le_work active)
  exact Nat.le_trans (Nat.le_add_right _ _) paid

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {representations baselineRepresentations :
    ∀ tag, Representation (tasks tag) (Board limits) (Board limits)}

/-- At fixed prices and recognition law, a dominating DAG has at most one
vertex per tick affordable by the baseline preparation after paying for a binding.
The family must have a valid request so that its footprint exposes investment. -/
theorem DominatesAt.vertex_count_le {prices : Weights} {law : Overlap.Law} {capacity : Nat}
    {candidate baseline : Organization limits} {baselinePreparation : SkillCost}
    (dominates : DominatesAt representations baselineRepresentations prices law capacity candidate baseline)
    (feasible : Feasible baselineRepresentations prices law capacity baseline
      (checks baselineRepresentations prices law baseline.memory baselinePreparation))
    (inhabited : Nonempty (Σ tag, (baselineRepresentations tag).ValidDisplay)) :
    candidate.dag.vertices.length ≤ (baselinePreparation.investment - prices.bind) / prices.tick := by
  obtain ⟨footprint, ⟨preparation, prepared, solves, rfl⟩, within⟩ := dominates _ feasible
  obtain ⟨⟨tag, baselineDisplay⟩⟩ := inhabited
  obtain ⟨display, _⟩ := (representations tag).covers
    ((baselineRepresentations tag).abstractInput baselineDisplay)
  obtain ⟨entry, known, standing, finished⟩ := (solves tag display).1
  obtain ⟨trace, output, ran⟩ := finished.some_submission
  have submitted : Submitted candidate.memory display.val trace output := ⟨entry, known, standing, ran⟩
  let execution := charge prices law trace
  let check : Check Input := ⟨⟨tag, (representations tag).abstractInput display⟩,
    preparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩⟩
  have covered := within check ⟨display, trace, output, rfl, submitted, rfl⟩
  obtain ⟨⟨⟨otherTag, otherInput⟩, actual⟩, ⟨otherDisplay, otherTrace, otherOutput, _, _, rfl⟩, below⟩ :=
    covered
  have noMore : preparation.investment ≤ baselinePreparation.investment := by
    simpa [check, SkillCost.add] using below.2.1
  have paid := Nat.le_trans prepared.investment_ge_vertices noMore
  apply (Nat.le_div_iff_mul_le prices.positive.1).mpr
  rw [Nat.mul_comm]
  omega

end Family

end Ink.Control.DAG
