import InkDAG

/-! A preparation lower bound for distinct two-site cues exposed at mastered roots. -/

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

private theorem branch_cue_sites {field : Field limits} {cases : Cases field}
    {arms : {sample // sample ∈ cases.samples} → Term limits} {cue : Observation limits}
    (exposed : RootCue (.branch field cases arms) cue) : cue.length = field.sites.length := by
  obtain ⟨response, stored⟩ := exposed
  obtain ⟨sample, _, association⟩ := List.mem_map.mp stored
  have facts := congrArg Prod.fst association
  change sample.val.facts = cue at facts
  rw [← facts]
  unfold Sample.facts
  rw [← List.length_map (as := field.sites.zip sample.val.val) Prod.fst]
  rw [List.map_fst_zip (Nat.le_of_eq sample.val.property.symm)]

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

private theorem nonempty_splice_root_cue {source : Code limits} {rest : Term limits}
    {cue : Observation limits} (nonempty : source ≠ .stop)
    (exposed : RootCue (Term.splice source rest) cue) :
    RootCue (Term.ofCode source) cue := by
  cases source with
  | stop => exact (nonempty rfl).elim
  | move => simp [Term.splice, RootCue, casesAt] at exposed
  | inferAt =>
    exact lookup_cue_iff.mpr (lookup_cue_iff.mp exposed)
  | require sensor tail =>
    obtain ⟨_, stored⟩ := exposed
    obtain ⟨sample, member, association⟩ := List.mem_map.mp stored
    have sameCue := congrArg Prod.fst association
    change sample.val.facts = cue at sameCue
    exact ⟨enter (Term.splice tail .stop),
      List.mem_map.mpr ⟨sample, member, by simp [sameCue]⟩⟩
  | sweep sensor body tail =>
    obtain ⟨_, stored⟩ := exposed
    obtain ⟨value, member, association⟩ := List.mem_map.mp stored
    have sameCue := congrArg Prod.fst association
    change (singletonSample sensor value).facts = cue at sameCue
    exact ⟨sweepCase sensor (Term.splice body .stop) (Term.splice tail .stop) value,
      List.mem_map.mpr ⟨value, member, by simp [sameCue]⟩⟩

private theorem no_cues {cues : List (Observation limits)} (impossible : ∀ cue ∈ cues, False) :
    cues = [] := by
  cases cues with
  | nil => rfl
  | cons cue cues => exact (impossible cue (by simp)).elim

private theorem empty_root_cues_paid {prices : Weights} {term : Term limits} {work : Nat}
    {cues : List (Observation limits)} (noCases : casesAt term = [])
    (exposed : ∀ cue ∈ cues, RootCue term cue) : prices.bind * cues.length ≤ work := by
  have empty := no_cues (fun cue member => by
    simpa [RootCue, noCases] using exposed cue member)
  simp [empty]

/-- A lesson pays for every distinct two-site cue newly exposed at its root.
An intact reused prefix can expose an old cue under a changed continuation. -/
theorem Study.Derives.new_root_cues_paid {prices : Weights} {earlier resulting : Memory limits}
    {mode : Study.Mode} {scope : Study.Scope limits} {term : Term limits} {work peak : Nat}
    (derivation : Study.Derives prices earlier resulting mode scope term work peak)
    (studying : mode = .study) (cues : List (Observation limits)) (distinct : cues.Nodup)
    (twoSites : ∀ cue ∈ cues, cue.length = 2)
    (exposed : ∀ cue ∈ cues, RootCue term cue)
    (fresh : ∀ cue ∈ cues, ∀ prior ∈ earlier.procedures, ¬ RootCue prior cue) :
    prices.bind * cues.length ≤ work := by
  induction derivation generalizing cues with
  | stop => exact empty_root_cues_paid rfl exposed
  | decline => exact empty_root_cues_paid rfl exposed
  | move => exact empty_root_cues_paid rfl exposed
  | «recall» => exact empty_root_cues_paid rfl exposed
  | call => exact empty_root_cues_paid rfl exposed
  | @lookup mode scope table rest work peak tail ih =>
    subst mode
    have card : cues.length ≤ table.rows.length := by
      apply Nat.le_trans (distinct.length_le_of_subset
        (by intro cue member; exact mem_case_observations (exposed cue member)))
      rw [List.length_map]
      simp only [casesAt]
      split
      · simp
      · exact List.length_filterMap_le _ _
    have paid := Nat.mul_le_mul_left prices.bind (Nat.le_trans card (Nat.le_max_right 1 _))
    change prices.bind * cues.length ≤
      prices.tick * (Ink.lookup table).ticks + prices.bind * max 1 table.rows.length + work
    omega
  | @branch mode scope field cases arms work peak allowed armPreparation ih =>
    subst mode
    by_cases primitive : PrimitiveTest (.branch field cases arms)
    · obtain ⟨sensor, rest, same⟩ := primitive
      have siteCount := congrArg
        (fun t : Term limits => match t with | .branch field _ _ => field.sites.length | _ => 0) same
      change field.sites.length = (sensorField sensor).sites.length at siteCount
      have one : field.sites.length = 1 := by simpa [sensorField] using siteCount
      have empty := no_cues (fun cue member => by
        have length := branch_cue_sites (exposed cue member)
        have two := twoSites cue member
        omega)
      simp [empty]
    · have card : cues.length ≤ cases.samples.length := by
        simpa [casesAt] using
          distinct.length_le_of_subset
            (fun _ member => mem_case_observations (exposed _ member))
      have paid := Nat.mul_le_mul_left prices.bind (Nat.le_trans card (Nat.le_max_right 1 _))
      change prices.bind * cues.length ≤ prices.tick * (field.sites.length + 1) +
        prices.bind * Study.branchDemand (.branch field cases arms) cases.samples.length +
        ((Study.distinctArms cases arms).map work).sum
      simp only [Study.branchDemand, ite_eq_right primitive]
      omega
  | sweep =>
    have empty := no_cues (fun cue member => by
      have one := sweep_cue_sites (exposed cue member)
      have two := twoSites cue member
      omega)
    simp [empty]
  | @reuse scope source rest sourceWork sourcePeak work peak invoked known outline tail ihOutline ihTail =>
    by_cases empty : source = .stop
    · subst source
      have paid : prices.bind * cues.length ≤ work := by
        apply ihTail (cues := cues) <;> first | rfl | assumption
      exact Nat.le_trans paid (Nat.le_add_left _ _)
    · have none := no_cues (fun cue member =>
        fresh cue member _ known (nonempty_splice_root_cue empty (exposed cue member)))
      simp [none]

namespace DAG

private theorem partition_length {α : Type} (select : α → Bool) (items : List α) :
    (items.filter select).length + (items.filter (fun item => !select item)).length =
      items.length := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    cases chosen : select item <;> simp [chosen] <;> omega

private theorem investment_eq_sum (prices : Weights) (effort : Term limits → Effort)
    (vertices : List (Term limits)) :
    (vertices.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
      (Study.linkCharge prices)).investment =
      (vertices.map (fun term => (effort term).work)).sum + (prices.tick + prices.bind) := by
  induction vertices with
  | nil => simp [Study.linkCharge, SkillCost.studyCharge]
  | cons vertex vertices ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    change (effort vertex).work + _ = _
    rw [ih, Nat.add_assoc]

open Classical in
private theorem ordered_work_pays_root_cues {prices : Weights}
    {organization : Organization limits} (effort : Term limits → Effort)
    (studies : ∀ term ∈ organization.dag.vertices,
      let earlier := organization.ancestors term
      let resulting := Study.install earlier term
      Study.Derives prices earlier resulting .study (Study.Completed resulting term)
        term (effort term).work (effort term).live)
    (pending prior : List (Term limits))
    (includes : ∀ term ∈ organization.dag.vertices, term ∈ prior ++ pending)
    (vertices : pending ⊆ organization.dag.vertices)
    (respects : pending.Pairwise (fun earlier later => ¬ organization.dag.before later earlier))
    (cues : List (Observation limits)) (distinct : cues.Nodup)
    (twoSites : ∀ cue ∈ cues, cue.length = 2)
    (unpaid : ∀ cue ∈ cues, ∀ term ∈ prior, ¬ RootCue term cue)
    (covered : ∀ cue ∈ cues, ∃ term ∈ pending, RootCue term cue) :
    prices.bind * cues.length ≤ (pending.map (fun term => (effort term).work)).sum := by
  induction pending generalizing prior cues with
  | nil =>
    have empty := no_cues (fun cue member => by simpa using covered cue member)
    simp [empty]
  | cons current later ih =>
    let select : Observation limits → Bool := fun cue => decide (RootCue current cue)
    let currentCues := cues.filter select
    let laterCues := cues.filter (fun cue => !select cue)
    have earlierInPrior : ∀ term ∈ (organization.ancestors current).procedures, term ∈ prior := by
      intro term ancestor
      have precedes := (organization.mem_ancestors term current).mp ancestor
      have inOrder := includes term (organization.dag.ends term current precedes).1
      rcases List.mem_append.mp inOrder with inPrior | pending
      · exact inPrior
      · rcases List.mem_cons.mp pending with same | inLater
        · exact (organization.dag.irrefl current (same ▸ precedes)).elim
        · exact ((List.pairwise_cons.mp respects).1 term inLater precedes).elim
    have currentDistinct : currentCues.Nodup := List.Sublist.nodup (by simp [currentCues]) distinct
    have laterDistinct : laterCues.Nodup := List.Sublist.nodup (by simp [laterCues]) distinct
    have currentPaid : prices.bind * currentCues.length ≤ (effort current).work := by
      apply (studies current (vertices (by simp))).new_root_cues_paid rfl currentCues currentDistinct
      · exact fun cue member => twoSites cue (List.mem_filter.mp member).1
      · intro cue member
        exact of_decide_eq_true (List.mem_filter.mp member).2
      · intro cue member term earlier
        exact unpaid cue (List.mem_filter.mp member).1 term (earlierInPrior term earlier)
    have laterMember : ∀ cue ∈ laterCues, cue ∈ cues ∧ ¬ RootCue current cue := by
      intro cue member
      simpa [laterCues, select] using member
    have laterPaid : prices.bind * laterCues.length ≤
        (later.map (fun term => (effort term).work)).sum := by
      apply ih (prior := prior ++ [current]) (cues := laterCues)
      · intro term vertex
        simpa [List.append_assoc] using includes term vertex
      · intro term member
        exact vertices (List.mem_cons_of_mem _ member)
      · exact (List.pairwise_cons.mp respects).2
      · exact laterDistinct
      · exact fun cue member => twoSites cue (laterMember cue member).1
      · intro cue member term earlier
        rcases List.mem_append.mp earlier with old | new
        · exact unpaid cue (laterMember cue member).1 term old
        · obtain rfl := List.mem_singleton.mp new
          exact (laterMember cue member).2
      · intro cue member
        obtain ⟨term, termIn, exposed⟩ := covered cue (laterMember cue member).1
        rcases List.mem_cons.mp termIn with rfl | termIn
        · exact ((laterMember cue member).2 exposed).elim
        · exact ⟨term, termIn, exposed⟩
    have split : currentCues.length + laterCues.length = cues.length := partition_length select cues
    rw [← split, Nat.mul_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add currentPaid laterPaid

/-- Every DAG preparation pays one binding for each distinct two-site observation
exposed at some mastered root, plus the compulsory standing link. -/
theorem Prepares.root_cues_investment {prices : Weights} {capacity : Nat}
    {organization : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation)
    (cues : List (Observation limits)) (distinct : cues.Nodup)
    (twoSites : ∀ cue ∈ cues, cue.length = 2)
    (covered : ∀ cue ∈ cues, ∃ term ∈ organization.memory.procedures, RootCue term cue) :
    prices.bind * cues.length + (prices.tick + prices.bind) ≤ preparation.investment := by
  obtain ⟨_, _, effort, studies, rfl⟩ := prepared
  obtain ⟨ordered, perm, respects⟩ := organization.dag.exists_linear_extension
  have work := ordered_work_pays_root_cues effort studies ordered []
    (by intro term vertex; exact perm.mem_iff.mpr vertex) perm.subset respects
    cues distinct twoSites (by simp)
    (fun cue member => by
      obtain ⟨term, vertex, exposed⟩ := covered cue member
      exact ⟨term, perm.mem_iff.mpr vertex, exposed⟩)
  have sum := (perm.map (fun term => (effort term).work)).sum_nat
  rw [sum] at work
  unfold preparationCharge
  rw [investment_eq_sum]
  exact Nat.add_le_add_right work _

end DAG

end Ink.Control
