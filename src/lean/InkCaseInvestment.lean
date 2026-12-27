import InkDAG

/-! A preparation lower bound for distinct multisite cues exposed by acquired code. -/

set_option autoImplicit false

namespace Ink.Control

open SkillModel

variable {limits : Limits}

/-- A root exposes a learned cue if it stores a response for the observation. -/
def RootCue (term : Term limits) (cue : Observation limits) : Prop :=
  ∃ response, (cue, response) ∈ casesAt term

private theorem mem_case_observations {term : Term limits} {cue : Observation limits}
    (exposed : RootCue term cue) : cue ∈ (casesAt term).map Prod.fst := by
  obtain ⟨response, stored⟩ := exposed
  exact List.mem_map.mpr ⟨(cue, response), stored, rfl⟩

private theorem sweep_cue_sites {sensor : Sensor limits} {body rest : Term limits}
    {cue : Observation limits} (exposed : RootCue (.sweep sensor body rest) cue) :
    cue.length = 1 := by
  obtain ⟨response, stored⟩ := exposed
  obtain ⟨value, _, association⟩ := List.mem_map.mp stored
  have facts := congrArg Prod.fst association
  change (singletonSample sensor value).facts = cue at facts
  rw [← facts]
  cases sensor <;> rfl

private theorem lookup_cue_iff {table : Table limits} {rest : Term limits}
    {cue : Observation limits} :
    RootCue (.inferAt table rest) cue ↔
      table.inputs.isEmpty = false ∧
        ∃ row ∈ table.rows, ∃ glyph, answer table row.2 = some glyph ∧
          cue = table.inputs.zip (row.2.map some) := by
  unfold RootCue
  cases inputs : table.inputs.isEmpty with
  | true => simp [casesAt, inputs]
  | false =>
    simp only [casesAt, inputs, Bool.false_eq_true, ite_false, eq_self, true_and]
    constructor
    · rintro ⟨response, stored⟩
      obtain ⟨row, member, association⟩ := List.mem_filterMap.mp stored
      cases resolved : answer table row.2 with
      | none => simp [resolved] at association
      | some glyph =>
        refine ⟨row, member, glyph, resolved, ?_⟩
        simp only [resolved, Option.map_some, Option.some.injEq] at association
        exact (congrArg Prod.fst association).symm
    · rintro ⟨row, member, glyph, resolved, rfl⟩
      exact ⟨.deposit table.target glyph rest,
        List.mem_filterMap.mpr ⟨row, member, by simp [resolved]⟩⟩

/-- The observations priced by lookup rows and branch cases. -/
private def rowObservations : Installation.Key limits → List (Observation limits)
  | .lookup table => (casesAt (.inferAt table .stop)).map Prod.fst
  | .branch field cases arms => (casesAt (.branch field cases arms)).map Prod.fst
  | _ => []

private theorem rowObservations_bounded (key : Installation.Key limits) :
    (rowObservations key).length ≤ key.weight := by
  cases key with
  | lookup table =>
    simp only [rowObservations, List.length_map, casesAt, Installation.Key.weight]
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_max_right _ _)
  | branch field cases arms =>
    simpa [rowObservations, casesAt, Installation.Key.weight] using Nat.le_max_right 1 cases.samples.length
  | _ => exact Nat.zero_le _

private theorem cue_has_key {term : Term limits} {cue : Observation limits}
    (exposed : RootCue term cue) (twoSites : 2 ≤ cue.length) :
    ∃ key, Installation.Key.ofInstruction term = some key ∧ cue ∈ rowObservations key := by
  cases term with
  | inferAt table rest =>
    refine ⟨.lookup table, rfl, ?_⟩
    exact mem_case_observations (lookup_cue_iff.mpr (lookup_cue_iff.mp exposed))
  | branch field cases arms =>
    refine ⟨.branch field cases arms, rfl, ?_⟩
    exact mem_case_observations exposed
  | sweep =>
    have one := sweep_cue_sites exposed
    omega
  | occupied =>
    obtain ⟨_, stored⟩ := exposed
    obtain ⟨_, _, same⟩ := List.mem_map.mp stored
    have length := congrArg (fun entry : Observation limits × Consequence limits => entry.1.length) same
    change 1 = cue.length at length
    omega
  | _ => simp [RootCue, casesAt] at exposed

private theorem rowObservations_total (keys : List (Installation.Key limits)) :
    (keys.flatMap rowObservations).length ≤ (keys.map Installation.Key.weight).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons key rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (rowObservations_bounded key) ih

namespace DAG

private theorem investment_eq_sum (effort : Term limits → Effort) (vertices : List (Term limits))
    (base : SkillCost) :
    (vertices.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
      base).investment = (vertices.map (fun term => (effort term).work)).sum + base.investment := by
  induction vertices with
  | nil => simp
  | cons vertex vertices ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    change (effort vertex).work + _ = _
    rw [ih, Nat.add_assoc]

/-- Every DAG preparation pays one binding for each distinct multisite observation
exposed by an acquired instruction, plus the compulsory standing link. -/
theorem Prepares.multisite_cues_investment {prices : Weights} {capacity : Nat}
    {organization : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation)
    (cues : List (Observation limits)) (distinct : cues.Nodup)
    (twoSites : ∀ cue ∈ cues, 2 ≤ cue.length)
    (covered : ∀ cue ∈ cues, ∃ reply, (cue, reply) ∈ organization.memory.associations) :
    prices.bind * cues.length + (prices.tick + prices.bind) ≤ preparation.investment := by
  obtain ⟨_, _, effort, _, rfl⟩ := prepared
  have included : cues ⊆ (Installation.installed organization.dag.vertices).flatMap rowObservations := by
    intro cue member
    obtain ⟨reply, association⟩ := covered cue member
    obtain ⟨term, vertex, localCase⟩ := List.mem_flatMap.mp association
    obtain ⟨instruction, localInstruction, stored⟩ := List.mem_flatMap.mp localCase
    obtain ⟨key, instructionKey, observed⟩ := cue_has_key ⟨reply, stored⟩ (twoSites cue member)
    exact List.mem_flatMap.mpr ⟨key, Installation.mem_installed.mpr
      (List.mem_flatMap.mpr ⟨term, vertex, List.mem_filterMap.mpr
        ⟨instruction, localInstruction, instructionKey⟩⟩), observed⟩
  have count : cues.length ≤ Installation.weight organization.dag.vertices :=
    Nat.le_trans (distinct.length_le_of_subset included)
      (rowObservations_total (Installation.installed organization.dag.vertices))
  have paid := Nat.mul_le_mul_left prices.bind count
  unfold preparationCharge
  rw [investment_eq_sum]
  change prices.bind * cues.length + (prices.tick + prices.bind) ≤
    _ + ((prices.tick + prices.bind) + prices.bind * Installation.weight organization.dag.vertices)
  omega

end DAG

end Ink.Control
