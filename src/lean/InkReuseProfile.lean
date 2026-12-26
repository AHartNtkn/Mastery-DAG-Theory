import InkReuse
import InkTableReuse

/-! The exact observations needed to compare work on fixed Ink consumers. -/

set_option autoImplicit false

namespace Ink

open SkillModel

variable {limits : Limits} {earlier later : MasteryState (Code limits)}

private def bindings (program : Code limits) : List (Code limits) :=
  (outline program).filterMap Moment.direct

private theorem mem_bindings {key program : Code limits} :
    key ∈ bindings program ↔
      ∃ moment ∈ outline program, moment.direct = some key := by
  exact List.mem_filterMap

private theorem bindings_sweep (sensor : Sensor limits) (body rest : Code limits) :
    bindings (.sweep sensor body rest) =
      .sweep sensor body .stop :: (bindings body ++ bindings rest) := by
  simp [bindings, outline, test, inside, suspend, resumeAt, List.filterMap_map,
    Function.comp_def]

private theorem binding_outline_subset {key program : Code limits}
    (occurs : key ∈ bindings program) : bindings key ⊆ bindings program := by
  induction program with
  | stop => simp [bindings, outline] at occurs
  | move _ rest ih =>
    change key ∈ bindings rest at occurs
    exact ih occurs
  | inferAt table rest ih =>
    change key ∈ .inferAt table .stop :: bindings rest at occurs
    rcases List.mem_cons.mp occurs with rfl | remaining
    · intro item member
      change item ∈ [.inferAt table .stop] at member
      exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp member))
    · exact fun _ item => List.mem_cons_of_mem _ (ih remaining item)
  | require sensor rest ih =>
    change key ∈ .require sensor .stop :: bindings rest at occurs
    rcases List.mem_cons.mp occurs with rfl | remaining
    · intro item member
      change item ∈ [.require sensor .stop] at member
      exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp member))
    · exact fun _ item => List.mem_cons_of_mem _ (ih remaining item)
  | sweep sensor body rest inBody inRest =>
    rw [bindings_sweep, List.mem_cons, List.mem_append] at occurs
    intro item member
    rw [bindings_sweep, List.mem_cons, List.mem_append]
    rcases occurs with rfl | bodyOccurs | restOccurs
    · rw [bindings_sweep] at member
      change item ∈ .sweep sensor body .stop :: (bindings body ++ []) at member
      rw [List.append_nil, List.mem_cons] at member
      exact member.imp_right Or.inl
    · exact Or.inr (Or.inl (inBody bodyOccurs member))
    · exact Or.inr (Or.inr (inRest restOccurs member))

private theorem easy_of_binding_in_easy {key binding : Code limits}
    (known : easy (machine limits) earlier key) (occurs : binding ∈ bindings key) :
    easy (machine limits) earlier binding := by
  obtain ⟨program, mastered, moment, member, direct⟩ := known
  obtain ⟨event, inOutline, same⟩ :=
    mem_bindings.mp (binding_outline_subset (mem_bindings.mpr ⟨moment, member, direct⟩) occurs)
  exact ⟨program, mastered, event, inOutline, same⟩

/-- Every automatic requirement or sweep is preserved literally. Every automatic
table is represented by one automatic table of the same width with matching rows
after uniform input-column swaps and row reordering. -/
def ReuseCovered (earlier later : MasteryState (Code limits)) : Prop :=
  (∀ sensor, easy (machine limits) earlier (.require sensor .stop) →
    easy (machine limits) later (.require sensor .stop)) ∧
  (∀ sensor body, easy (machine limits) earlier (.sweep sensor body .stop) →
    easy (machine limits) later (.sweep sensor body .stop)) ∧
  (∀ table, easy (machine limits) earlier (.inferAt table .stop) →
    ∃ source : Table limits, source.inputs.length = table.inputs.length ∧
      easy (machine limits) later (.inferAt source .stop) ∧ ∃ moves : List Nat,
        (moves.foldl (fun rows index => rows.map (turn index)) source.rows).Perm table.rows)

private theorem binding_command {key program : Code limits} (occurs : key ∈ bindings program) :
    (∃ sensor, key = .require sensor .stop) ∨
    (∃ sensor body, key = .sweep sensor body .stop) ∨
    (∃ table, key = .inferAt table .stop) := by
  induction program with
  | stop => simp [bindings, outline] at occurs
  | move step rest ih => exact ih (by simpa [bindings, outline, walk] using occurs)
  | inferAt table rest ih =>
    change key ∈ .inferAt table .stop :: bindings rest at occurs
    rcases List.mem_cons.mp occurs with rfl | inRest
    · exact Or.inr (Or.inr ⟨table, rfl⟩)
    · exact ih inRest
  | require sensor rest ih =>
    change key ∈ .require sensor .stop :: bindings rest at occurs
    rcases List.mem_cons.mp occurs with rfl | inRest
    · exact Or.inl ⟨sensor, rfl⟩
    · exact ih inRest
  | sweep sensor body rest bodyIH restIH =>
    rw [bindings_sweep, List.mem_cons, List.mem_append] at occurs
    rcases occurs with rfl | insideBody | inRest
    · exact Or.inr (Or.inl ⟨sensor, body, rfl⟩)
    · exact bodyIH insideBody
    · exact restIH inRest

/-- A direct binding has a direct occurrence in its own standalone outline. -/
theorem direct_in_own_outline {program key : Code limits} {event : Event limits}
    (member : event ∈ outline program) (direct : event.direct = some key) :
    ∃ source ∈ outline key, source.direct = some key := by
  rcases binding_command (mem_bindings.mpr ⟨event, member, direct⟩) with
    ⟨sensor, rfl⟩ | ⟨sensor, body, rfl⟩ | ⟨table, rfl⟩
  · exact ⟨probe sensor, List.mem_cons_self, rfl⟩
  · exact ⟨test sensor body, List.mem_cons_self, rfl⟩
  · exact ⟨lookup table, List.mem_cons_self, rfl⟩

/-- If a binding has zero demand, each binding in its standalone outline also has zero demand. -/
theorem cold_zero_of_binding_of_cold_zero {program key binding : Code limits}
    {source event : Event limits}
    (member : source ∈ outline program) (direct : source.direct = some key)
    (zero : cold (machine limits) later key = 0)
    (inKey : event ∈ outline key) (binds : event.direct = some binding) :
    cold (machine limits) later binding = 0 := by
  classical
  have fromEasy (known : easy (machine limits) later key) :=
    cold_eq_zero_of_easy (machine limits)
      (easy_of_binding_in_easy known (mem_bindings.mpr ⟨event, inKey, binds⟩))
  rcases binding_command (mem_bindings.mpr ⟨source, member, direct⟩) with
    ⟨sensor, rfl⟩ | ⟨sensor, body, rfl⟩ | ⟨table, rfl⟩
  · exact fromEasy (by simpa [cold, machine, demand] using zero)
  · exact fromEasy (by simpa [cold, machine, demand] using zero)
  · have same : event = lookup table := List.mem_singleton.mp inKey
    have keySame : binding = Code.inferAt table .stop := by
      simpa [same, lookup, eq_comm] using binds
    simpa only [keySame] using zero

/-- Work on all fixed consumers weakly improves exactly under literal requirement
and sweep coverage and equal-width table reuse. -/
theorem study_work_le_iff_reuse_covered (weights : Weights) :
    (∀ program, (study (machine limits) weights later program).work ≤
      (study (machine limits) weights earlier program).work) ↔ ReuseCovered earlier later := by
  classical
  rw [study_work_le_iff_easy_zero]
  constructor
  · intro zero
    refine ⟨?_, ?_, ?_⟩
    · intro sensor known
      simpa [cold, machine, demand] using zero _ known
    · intro sensor body known
      simpa [cold, machine, demand] using zero _ known
    · intro table known
      exact (table_demand_zero_iff _ table).mp (zero _ known)
  · rintro ⟨requirements, sweeps, tables⟩ key known
    have origin : ∃ program, key ∈ bindings program := by
      obtain ⟨program, _, moment, occurs, direct⟩ := known
      exact ⟨program, mem_bindings.mpr ⟨moment, occurs, direct⟩⟩
    obtain ⟨program, occurs⟩ := origin
    rcases binding_command occurs with
      ⟨sensor, rfl⟩ | ⟨sensor, body, rfl⟩ | ⟨table, rfl⟩
    · exact cold_eq_zero_of_easy (machine limits) (requirements sensor known)
    · exact cold_eq_zero_of_easy (machine limits) (sweeps sensor body known)
    · exact (table_demand_zero_iff _ table).mpr (tables table known)

/-- Testing standalone requirements, sweeps and tables suffices for all fixed consumers.
When a sweep is easy, the same mastered occurrence makes its body bindings easy,
so savings inside its body cannot hide a loss on the guard. -/
theorem study_work_le_iff_single_commands (weights : Weights) :
    (∀ program, (study (machine limits) weights later program).work ≤
      (study (machine limits) weights earlier program).work) ↔
      (∀ sensor, (study (machine limits) weights later (.require sensor .stop)).work ≤
        (study (machine limits) weights earlier (.require sensor .stop)).work) ∧
      (∀ sensor body, (study (machine limits) weights later (.sweep sensor body .stop)).work ≤
        (study (machine limits) weights earlier (.sweep sensor body .stop)).work) ∧
      (∀ table, (study (machine limits) weights later (.inferAt table .stop)).work ≤
        (study (machine limits) weights earlier (.inferAt table .stop)).work) := by
  constructor
  · exact fun lower => ⟨fun _ => lower _, fun _ _ => lower _, fun _ => lower _⟩
  · rintro ⟨requirements, sweeps, tables⟩
    apply (study_work_le_iff_easy_zero weights).mpr
    intro key known
    have noMasking : ∀ event ∈ outline key, ∀ binding,
        event.direct = some binding → easy (machine limits) earlier binding :=
      fun event member _ direct =>
        easy_of_binding_in_easy known (mem_bindings.mpr ⟨event, member, direct⟩)
    obtain ⟨program, _, moment, occurs, direct⟩ := known
    rcases binding_command (mem_bindings.mpr ⟨moment, occurs, direct⟩) with
      ⟨sensor, rfl⟩ | ⟨sensor, body, rfl⟩ | ⟨table, rfl⟩
    · exact cold_eq_zero_of_study_work_le weights (requirements sensor) noMasking
        (moment := probe sensor) List.mem_cons_self rfl
    · exact cold_eq_zero_of_study_work_le weights (sweeps sensor body) noMasking
        (moment := test sensor body) List.mem_cons_self rfl
    · exact cold_eq_zero_of_study_work_le weights (tables table) noMasking
        (moment := lookup table) List.mem_cons_self rfl

end Ink
