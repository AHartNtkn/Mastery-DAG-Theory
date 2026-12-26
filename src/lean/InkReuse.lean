import InkMachine

/-! Fixed-state reuse of deliberate bindings on Ink outlines. -/

set_option autoImplicit false

namespace Ink

open SkillModel

variable {limits : Limits} {earlier later : MasteryState (Code limits)}

/-- Zero demand for each formerly automatic key allows all its table assemblies to be reused. -/
theorem cold_le_of_easy_zero
    (covered : ∀ key, easy (machine limits) earlier key → cold (machine limits) later key = 0) :
    ∀ key, cold (machine limits) later key ≤ cold (machine limits) earlier key := by
  classical
  intro key
  change demand (easy (machine limits) later) key ≤ demand (easy (machine limits) earlier) key
  unfold demand
  split
  · apply (optimum _ _ _).2
    apply transfer (optimum _ _ _).1
    intro table size seen
    have zero := covered _ seen
    change load (easy (machine limits) later) table.inputs.length table.rows = 0 at zero
    rw [← zero, ← size]
    exact (optimum _ _ _).1
  · rename_i _ notTable
    by_cases known : easy (machine limits) earlier key
    · have zero := covered _ known
      change demand (easy (machine limits) later) key = 0 at zero
      unfold demand at zero
      split at zero
      · exact (notTable _ rfl).elim
      · simp [known, zero]
    · by_cases laterKnown : easy (machine limits) later key <;> simp [known, laterKnown]

/-- Cold demand of the direct binding, or zero when there is no direct binding. -/
noncomputable def directDemand (mastered : MasteryState (Code limits)) (event : Event limits) : Nat :=
  (event.direct.map (cold (machine limits) mastered)).getD 0

/-- A trace's physical work is fixed and the rest is priced direct demand. -/
theorem work_eq_tick_add_binding (weights : Weights)
    (mastered : MasteryState (Code limits)) (trace : Trace (Code limits)) :
    (SkillModel.measure (machine limits) weights mastered trace).work =
      weights.tick * (trace.map Moment.ticks).sum +
        weights.bind * (trace.map (directDemand mastered)).sum := by
  induction trace with
  | nil => simp [SkillModel.measure]
  | cons moment rest ih =>
    change momentWork (machine limits) weights mastered moment +
      (SkillModel.measure (machine limits) weights mastered rest).work = _
    rw [ih]
    simp only [momentWork, directDemand, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- A fixed consumer with only automatic source bindings exposes each lost binding. -/
theorem cold_eq_zero_of_study_work_le (weights : Weights) {program : Code limits}
    (lower : (study (machine limits) weights later program).work ≤
      (study (machine limits) weights earlier program).work)
    (automatic : ∀ event ∈ outline program, ∀ key,
      event.direct = some key → easy (machine limits) earlier key)
    {moment : Event limits} (member : moment ∈ outline program)
    {key : Code limits} (direct : moment.direct = some key) :
    cold (machine limits) later key = 0 := by
  have free : ∀ event ∈ outline program, directDemand earlier event = 0 := by
    intro event inOutline
    cases binding : event.direct with
    | none => simp [directDemand, binding]
    | some bindingKey =>
      simp [directDemand, binding,
        cold_eq_zero_of_easy (machine limits) (automatic event inOutline bindingKey binding)]
  have freeSum : ((outline program).map (directDemand earlier)).sum = 0 :=
    List.sum_eq_zero_iff_forall_eq_nat.mpr (by simpa using free)
  change (SkillModel.measure (machine limits) weights later (outline program)).work ≤
    (SkillModel.measure (machine limits) weights earlier (outline program)).work at lower
  rw [work_eq_tick_add_binding, work_eq_tick_add_binding, freeSum, Nat.mul_zero, Nat.add_zero] at lower
  have zero : weights.bind * ((outline program).map (directDemand later)).sum = 0 := by
    omega
  have paidSum := (Nat.mul_eq_zero.mp zero).resolve_left (Nat.ne_of_gt weights.positive.2.1)
  have freeMoment := (List.sum_eq_zero_iff_forall_eq_nat.mp paidSum) (directDemand later moment)
    (List.mem_map_of_mem member)
  simpa [directDemand, direct] using freeMoment

/-- Work on all fixed outlines is weakly lower exactly when every formerly automatic key
has zero deliberate demand. -/
theorem study_work_le_iff_easy_zero (weights : Weights) :
    (∀ program, (study (machine limits) weights later program).work ≤
      (study (machine limits) weights earlier program).work) ↔
    ∀ key, easy (machine limits) earlier key → cold (machine limits) later key = 0 := by
  constructor
  · intro lower key easyKey
    obtain ⟨program, mastered, moment, member, direct⟩ := easyKey
    exact cold_eq_zero_of_study_work_le weights (lower program)
      (fun event occurs _ binding => ⟨program, mastered, event, occurs, binding⟩)
      member direct
  · intro covered program
    exact (measure_le_of_cold_le (machine limits) weights (cold_le_of_easy_zero covered) _).1

/-- Adding common mastery preserves the zero-demand coverage condition. -/
theorem easy_zero_with_common
    (covered : ∀ key, easy (machine limits) earlier key → cold (machine limits) later key = 0)
    (common : MasteryState (Code limits)) :
    ∀ key, easy (machine limits) (fun program => earlier program ∨ common program) key →
      cold (machine limits) (fun program => later program ∨ common program) key = 0 := by
  rintro key ⟨program, prior | additional, evidence⟩
  · have lower : cold (machine limits) (fun program => later program ∨ common program) key ≤
        cold (machine limits) later key :=
      (machine limits).antitone (fun _ => easy_mono (machine limits) (fun _ => Or.inl)) key
    rw [covered key ⟨program, prior, evidence⟩] at lower
    exact Nat.eq_zero_of_le_zero lower
  · exact cold_eq_zero_of_easy (machine limits) ⟨program, Or.inr additional, evidence⟩

private def prefixMoves : Nat → Code limits → Code limits
  | 0, program => program
  | count + 1, program => .move ⟨(1, 0), by decide⟩ (prefixMoves count program)

private theorem prefixMoves_length (count : Nat) (program : Code limits) :
    (outline (prefixMoves count program)).length = count + (outline program).length := by
  induction count with
  | zero => simp [prefixMoves]
  | succ count ih => simp [prefixMoves, outline, ih]; omega

private theorem prefixMoves_work (weights : Weights) (mastered : MasteryState (Code limits))
    (count : Nat) (program : Code limits) :
    (study (machine limits) weights mastered (prefixMoves count program)).work =
      count * weights.tick + (study (machine limits) weights mastered program).work := by
  induction count with
  | zero => simp [prefixMoves]
  | succ count ih =>
    change momentWork (machine limits) weights mastered walk +
      (study (machine limits) weights mastered (prefixMoves count program)).work = _
    rw [ih]
    simp [momentWork, walk, Nat.succ_mul]; omega

/-- At bounded outline lengths, the characterization can use only programs unmastered in
both states. Any outline can be prefixed with enough movement to escape both bounds. -/
theorem unmastered_study_work_le_iff_easy_zero (weights : Weights) {bound : Nat}
    (earlierBound : ∀ program, earlier program → (outline program).length ≤ bound)
    (laterBound : ∀ program, later program → (outline program).length ≤ bound) :
    (∀ program, ¬ earlier program → ¬ later program →
      (study (machine limits) weights later program).work ≤
        (study (machine limits) weights earlier program).work) ↔
    ∀ key, easy (machine limits) earlier key → cold (machine limits) later key = 0 := by
  rw [← study_work_le_iff_easy_zero weights]
  constructor
  · intro lower program
    have long : bound < (outline (prefixMoves (bound + 1) program)).length := by
      rw [prefixMoves_length]
      omega
    have work := lower (prefixMoves (bound + 1) program)
      (fun known => Nat.not_lt_of_ge (earlierBound _ known) long)
      (fun known => Nat.not_lt_of_ge (laterBound _ known) long)
    simpa only [prefixMoves_work, Nat.add_le_add_iff_left] using work
  · intro lower program _ _
    exact lower program

/-- For states supported by finite lists, outlines unmastered in both states suffice to test
zero-demand coverage. -/
theorem finite_unmastered_study_work_le_iff_easy_zero (weights : Weights)
    (earlierPrograms laterPrograms : List (Code limits))
    (earlierSupport : ∀ program, earlier program → program ∈ earlierPrograms)
    (laterSupport : ∀ program, later program → program ∈ laterPrograms) :
    (∀ program, ¬ earlier program → ¬ later program →
      (study (machine limits) weights later program).work ≤
        (study (machine limits) weights earlier program).work) ↔
    ∀ key, easy (machine limits) earlier key → cold (machine limits) later key = 0 := by
  let lengths := (earlierPrograms ++ laterPrograms).map fun program => (outline program).length
  have bounded (program : Code limits) (listed : program ∈ earlierPrograms ++ laterPrograms) :
      (outline program).length ≤ lengths.max?.getD 0 :=
    List.le_max?_getD_of_mem (List.mem_map_of_mem listed)
  exact unmastered_study_work_le_iff_easy_zero weights
    (fun program known => bounded program (List.mem_append_left _ (earlierSupport program known)))
    (fun program known => bounded program (List.mem_append_right _ (laterSupport program known)))

end Ink
