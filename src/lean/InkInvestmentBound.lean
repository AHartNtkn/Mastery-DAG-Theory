import InkDAG

/-! Lower bounds on learning effort. Each decision has to be learned somewhere, and each
skill takes physical work. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits}

/-- Learning any skill other than `stop` takes at least one tick of effort. -/
theorem LearnsAt.tick_le {prices : Weights} {earlier : Memory limits} {term : Term limits} {effort : Nat}
    (learns : LearnsAt prices earlier term effort) (active : term ≠ .stop) : prices.tick ≤ effort := by
  obtain ⟨_, _, _, rfl⟩ := learnsAt_iff.mp learns
  have practised : 1 ≤ practiceTicks term := by
    cases term <;> first | exact (active rfl).elim | (simp only [practiceTicks]; omega)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ practised) (Nat.le_add_right _ _)

/-- The decisions a procedure asks for, apart from where they lead. -/
def Demands (term : Term limits) (decision : Installation.Key limits) : Prop :=
  ∃ key ∈ Installation.keys term, key.withoutDestinations = decision

private theorem demands_cons {head : Term limits} {rest : List (Term limits)}
    {decision : Installation.Key limits} :
    (∃ key ∈ (head :: rest).filterMap Installation.Key.ofInstruction, key.withoutDestinations = decision) ↔
      (∃ key, Installation.Key.ofInstruction head = some key ∧ key.withoutDestinations = decision) ∨
        ∃ key ∈ rest.filterMap Installation.Key.ofInstruction, key.withoutDestinations = decision := by
  simp only [List.mem_filterMap, List.mem_cons, exists_eq_or_imp]
  constructor
  · rintro ⟨key, first | later, same⟩
    · exact Or.inl ⟨key, first, same⟩
    · exact Or.inr ⟨key, later, same⟩
  · rintro (⟨key, first, same⟩ | ⟨key, later, same⟩)
    · exact ⟨key, Or.inl first, same⟩
    · exact ⟨key, Or.inr later, same⟩

private theorem demands_append {first second : List (Term limits)} {decision : Installation.Key limits} :
    (∃ key ∈ (first ++ second).filterMap Installation.Key.ofInstruction, key.withoutDestinations = decision) ↔
      (∃ key ∈ first.filterMap Installation.Key.ofInstruction, key.withoutDestinations = decision) ∨
        ∃ key ∈ second.filterMap Installation.Key.ofInstruction, key.withoutDestinations = decision := by
  simp only [List.filterMap_append, List.mem_append, or_and_right, exists_or]

private theorem demands_flatMap {Item : Type} {items : List Item} {terms : Item → List (Term limits)}
    {decision : Installation.Key limits} :
    (∃ key ∈ (items.flatMap terms).filterMap Installation.Key.ofInstruction,
        key.withoutDestinations = decision) ↔
      ∃ item ∈ items, ∃ key ∈ (terms item).filterMap Installation.Key.ofInstruction,
        key.withoutDestinations = decision := by
  simp only [List.mem_filterMap, List.mem_flatMap]
  constructor
  · rintro ⟨key, ⟨term, ⟨item, member, listed⟩, keyed⟩, same⟩
    exact ⟨item, member, key, ⟨term, listed, keyed⟩, same⟩
  · rintro ⟨item, member, key, ⟨term, listed, keyed⟩, same⟩
    exact ⟨key, ⟨term, ⟨item, member, listed⟩, keyed⟩, same⟩

private theorem splice_demands (source : Code limits) (rest : Term limits) {decision : Installation.Key limits}
    (demanded : Demands (Term.splice source rest) decision) :
    Demands (Term.ofCode source) decision ∨ Demands rest decision := by
  unfold Demands Installation.keys at *
  induction source with
  | stop => exact Or.inr demanded
  | move step tail ih =>
    simp only [Term.ofCode, Term.splice, instructions, demands_cons] at demanded ih ⊢
    exact demanded.elim (fun head => Or.inl (Or.inl head)) (fun later => (ih later).imp_left Or.inr)
  | inferAt table tail ih =>
    simp only [Term.ofCode, Term.splice, instructions, demands_cons] at demanded ih ⊢
    exact demanded.elim (fun head => Or.inl (Or.inl head)) (fun later => (ih later).imp_left Or.inr)
  | require sensor tail ih =>
    cases sensor with
    | occupied offset =>
      simp only [Term.ofCode, Term.splice, Term.require, instructions, demands_cons] at demanded ih ⊢
      refine demanded.elim (fun ⟨key, keyed, same⟩ => Or.inl (Or.inl ?_)) (fun later => (ih later).imp_left Or.inr)
      cases keyed
      exact ⟨_, rfl, same⟩
    | isGlyph offset glyph =>
      simp only [Term.ofCode, Term.splice, Term.require, instructions, demands_cons, demands_flatMap]
        at demanded ih ⊢
      refine demanded.elim (fun ⟨key, keyed, same⟩ => Or.inl (Or.inl ?_)) (fun ⟨item, member, later⟩ =>
        (ih later).imp_left fun earlier => Or.inr ⟨item, member, earlier⟩)
      cases keyed
      exact ⟨_, rfl, same⟩
  | sweep sensor body tail _ ih =>
    simp only [Term.ofCode, Term.splice, instructions, demands_cons, demands_append] at demanded ih ⊢
    rcases demanded with ⟨key, keyed, same⟩ | inBody | later
    · cases keyed
      exact Or.inl (Or.inl ⟨_, rfl, same⟩)
    · exact Or.inl (Or.inr (Or.inl inBody))
    · exact (ih later).imp_left fun earlier => Or.inr (Or.inr earlier)

/-- Every decision that a procedure demands is learned with it or was demanded by a mastered
procedure. Reuse can change only where the decision leads. -/
theorem Derives.demands_covered {prices : Weights} {earlier resulting : Memory limits} {mode : Mode}
    {scope : Scope limits} {term : Term limits} {learned : List (Installation.Key limits)}
    {work peak : Nat} {decision : Installation.Key limits}
    (derives : Derives prices earlier resulting mode scope term learned work peak)
    (studied : mode = .study) (demanded : Demands term decision) :
    (∃ key ∈ learned, key.withoutDestinations = decision) ∨
      ∃ prior ∈ earlier.procedures, Demands prior decision := by
  have extend {some more : List (Installation.Key limits)} (included : some ⊆ more)
      (covered : (∃ key ∈ some, key.withoutDestinations = decision) ∨
        ∃ prior ∈ earlier.procedures, Demands prior decision) :
      (∃ key ∈ more, key.withoutDestinations = decision) ∨
        ∃ prior ∈ earlier.procedures, Demands prior decision :=
    covered.imp_left fun ⟨key, member, same⟩ => ⟨key, included member, same⟩
  induction derives with
  | stop | decline =>
    obtain ⟨_, impossible, _⟩ := demanded
    cases impossible
  | «recall» =>
    subst studied
    exact Or.inl demanded
  | move _ ih =>
    simp only [Demands, Installation.keys, instructions, demands_cons] at demanded
    rcases demanded with ⟨_, impossible, _⟩ | later
    · cases impossible
    · exact ih studied later
  | lookup _ ih | occupied _ ih =>
    subst studied
    simp only [Demands, Installation.keys, instructions, demands_cons] at demanded
    rcases demanded with ⟨key, keyed, same⟩ | later
    · cases keyed
      exact Or.inl ⟨_, List.mem_cons_self, same⟩
    · exact extend (List.subset_append_right _ _) (ih rfl later)
  | @branch _ _ _ _ arms _ _ _ _ _ ih =>
    subst studied
    simp only [Demands, Installation.keys, instructions, demands_cons, demands_flatMap] at demanded
    rcases demanded with ⟨key, keyed, same⟩ | ⟨entry, attached, later⟩
    · cases keyed
      exact Or.inl ⟨_, List.mem_cons_self, same⟩
    · have arm : arms entry ∈ distinctArms _ arms := by
        simp only [distinctArms, List.mem_eraseDups]
        exact List.mem_map.mpr ⟨entry, attached, rfl⟩
      exact extend (fun key member => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, arm, member⟩))
        (ih _ arm rfl later)
  | sweep _ _ first second | call _ _ _ _ _ first second =>
    subst studied
    simp only [Demands, Installation.keys, instructions, demands_cons, demands_append] at demanded
    rcases demanded with ⟨key, keyed, same⟩ | inFirst | inSecond
    · cases keyed
      exact Or.inl ⟨_, List.mem_cons_self, same⟩
    · exact extend (fun key member => List.mem_append_right _ (List.mem_append_left _ member)) (first rfl inFirst)
    · exact extend (fun key member => List.mem_append_right _ (List.mem_append_right _ member)) (second rfl inSecond)
  | reuse _ known _ _ _ tail =>
    exact (splice_demands _ _ demanded).elim (fun prior => Or.inr ⟨_, known, prior⟩) (tail rfl)

/-- A demanded decision that no prerequisite demands is new to the skill. -/
private theorem unmastered_covers {earlier : Memory limits} {learned : List (Installation.Key limits)}
    {decision : Installation.Key limits}
    (covered : (∃ key ∈ learned, key.withoutDestinations = decision) ∨
      ∃ prior ∈ earlier.procedures, Demands prior decision) :
    (∃ key ∈ Installation.unmastered earlier.procedures learned, key.withoutDestinations = decision) ∨
      ∃ prior ∈ earlier.procedures, Demands prior decision := by
  classical
  rcases covered with ⟨key, member, same⟩ | prior
  · by_cases mastered : key ∈ earlier.procedures.flatMap Installation.keys
    · obtain ⟨prior, known, keyed⟩ := List.mem_flatMap.mp mastered
      exact Or.inr ⟨prior, known, key, keyed, same⟩
    · exact Or.inl ⟨key, Installation.mem_unmastered.mpr ⟨member, mastered⟩, same⟩
  · exact Or.inr prior

private theorem sum_le_of_covered {decisions keys : List (Installation.Key limits)}
    (distinct : decisions.Nodup)
    (covered : ∀ decision ∈ decisions, ∃ key ∈ keys, key.withoutDestinations = decision) :
    (decisions.map Installation.Key.weight).sum ≤ Installation.weight keys := by
  let source (decision : {decision // decision ∈ decisions}) := (covered _ decision.property).choose
  have spec (decision : {decision // decision ∈ decisions}) := (covered _ decision.property).choose_spec
  have separate : (decisions.attach.map source).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have attached : decisions.attach.Pairwise (fun first second => first.val ≠ second.val) := by
      rw [← List.pairwise_map (f := Subtype.val) (R := (· ≠ ·)), List.attach_map_subtype_val]
      exact List.nodup_iff_pairwise_ne.mp distinct
    exact attached.imp fun {first second} different same => different
      ((spec first).2.symm.trans ((congrArg _ same).trans (spec second).2))
  have total : ((decisions.attach.map source).map Installation.Key.weight).sum =
      (decisions.map Installation.Key.weight).sum := by
    rw [List.map_map]
    have same : (Installation.Key.weight ∘ source) = fun decision => Installation.Key.weight decision.val := by
      funext decision
      exact ((Installation.Key.weight_withoutDestinations _).symm.trans (congrArg _ (spec decision).2))
    rw [same, List.attach_map_val]
  rw [← total]
  refine Installation.sum_le_weight separate ?_
  intro key member
  obtain ⟨decision, _, rfl⟩ := List.mem_map.mp member
  exact (spec decision).1

/-- Learning a skill binds every decision it demands that none of its prerequisites demands. -/
theorem Derives.new_demands_le {prices : Weights} {earlier resulting : Memory limits}
    {scope : Scope limits} {term : Term limits} {learned : List (Installation.Key limits)}
    {work peak : Nat} (derives : Derives prices earlier resulting .study scope term learned work peak)
    (decisions : List (Installation.Key limits)) (distinct : decisions.Nodup)
    (demanded : ∀ decision ∈ decisions, Demands term decision)
    (fresh : ∀ decision ∈ decisions, ∀ prior ∈ earlier.procedures, ¬ Demands prior decision) :
    (decisions.map Installation.Key.weight).sum ≤
      Installation.weight (Installation.unmastered earlier.procedures learned) :=
  sum_le_of_covered distinct fun decision member =>
    (unmastered_covers (derives.demands_covered rfl (demanded decision member))).resolve_right
      fun ⟨prior, known, demands⟩ => fresh decision member prior known demands

/-- No way of learning a skill avoids its physical work or the decisions that its prerequisites
do not demand. -/
theorem LearnsAt.floor {prices : Weights} {earlier : Memory limits} {term : Term limits} {effort : Nat}
    (learns : LearnsAt prices earlier term effort)
    (decisions : List (Installation.Key limits)) (distinct : decisions.Nodup)
    (demanded : ∀ decision ∈ decisions, Demands term decision)
    (fresh : ∀ decision ∈ decisions, ∀ prior ∈ earlier.procedures, ¬ Demands prior decision) :
    prices.tick * practiceTicks term + prices.bind * (decisions.map Installation.Key.weight).sum ≤ effort := by
  obtain ⟨_, _, derives, rfl⟩ := learnsAt_iff.mp learns
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (derives.new_demands_le decisions distinct demanded fresh)) _

/-- A way of studying a skill that leaves the listed decisions to learn takes at most their effort
and its physical work. -/
theorem Derives.learnsAt_within {prices : Weights} {earlier : Memory limits} {term : Term limits}
    {learned : List (Installation.Key limits)} {work peak : Nat}
    (derives : Derives prices earlier (install earlier term) .study (Completed (install earlier term) term)
      term learned work peak) :
    ∃ effort, LearnsAt prices earlier term effort ∧ effort ≤
      prices.tick * practiceTicks term + prices.bind * (learned.map Installation.Key.weight).sum := by
  refine ⟨_, ⟨learned, work, peak, derives, rfl⟩, ?_⟩
  rw [derives.work_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans
    (Installation.weight_mono fun _ member => (Installation.mem_unmastered.mp member).1)
    (Installation.weight_le_sum _))) _

/-- When the listed decisions are distinct, demanded by the skill and by none of its prerequisites,
that way of studying is the cheapest. -/
theorem Derives.least_effort {prices : Weights} {earlier : Memory limits} {term : Term limits}
    {learned : List (Installation.Key limits)} {work peak : Nat}
    (derives : Derives prices earlier (install earlier term) .study (Completed (install earlier term) term)
      term learned work peak)
    (distinct : (learned.map Installation.Key.withoutDestinations).Nodup)
    (demanded : ∀ key ∈ learned, Demands term key.withoutDestinations)
    (fresh : ∀ key ∈ learned, ∀ prior ∈ earlier.procedures, ¬ Demands prior key.withoutDestinations) :
    let least := prices.tick * practiceTicks term + prices.bind * (learned.map Installation.Key.weight).sum
    LearnsAt prices earlier term least ∧ ∀ effort, LearnsAt prices earlier term effort → least ≤ effort := by
  have floor : ∀ effort, LearnsAt prices earlier term effort →
      prices.tick * practiceTicks term + prices.bind * (learned.map Installation.Key.weight).sum ≤ effort := by
    intro effort learns
    have bound := learns.floor _ distinct
      (by rintro _ member; obtain ⟨key, listed, rfl⟩ := List.mem_map.mp member; exact demanded key listed)
      (by rintro _ member; obtain ⟨key, listed, rfl⟩ := List.mem_map.mp member; exact fresh key listed)
    rw [List.map_map] at bound
    have same : Installation.Key.weight ∘ Installation.Key.withoutDestinations =
        (Installation.Key.weight : Installation.Key limits → Nat) :=
      funext Installation.Key.weight_withoutDestinations
    rwa [same] at bound
  obtain ⟨effort, learns, within⟩ := derives.learnsAt_within
  exact ⟨Nat.le_antisymm within (floor _ learns) ▸ learns, floor⟩

end Ink.Control.Study

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits}

/-- The total effort is the sum of the efforts of the skills. -/
theorem preparationCharge_investment (organization : Organization limits) (effort : Term limits → Nat) :
    (preparationCharge organization effort).investment = (organization.vertices.map effort).sum := by
  unfold preparationCharge
  induction organization.vertices with
  | nil => rfl
  | cons term terms ih => simpa [SkillCost.add, SkillCost.studyCharge] using ih

/-- The total effort covers a tick for every distinct skill, except possibly one trivial
skill that stops at once. -/
theorem Prepares.investment_ge_vertices {prices : Weights} {capacity : Nat}
    {organization : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation) :
    prices.tick * organization.vertices.length ≤ preparation.investment + prices.tick := by
  classical
  obtain ⟨_, effort, learned, rfl⟩ := prepared
  rw [preparationCharge_investment]
  have paid : ∀ term ∈ organization.vertices, term ≠ .stop → prices.tick ≤ effort term :=
    fun term member active => (learned term member).tick_le active
  have distinct := organization.nodup
  have strong : prices.tick * organization.vertices.length ≤
      (organization.vertices.map effort).sum +
        if Term.stop ∈ organization.vertices then prices.tick else 0 := by
    clear learned
    revert paid distinct
    induction organization.vertices with
    | nil => simp
    | cons term terms ih =>
      intro paid distinct
      obtain ⟨fresh, noRepeats⟩ := List.nodup_cons.mp distinct
      have rest := ih (fun prior known => paid prior (List.mem_cons_of_mem _ known)) noRepeats
      by_cases trivialSkill : term = .stop
      · subst trivialSkill
        simp only [fresh, ite_false, List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ,
          List.mem_cons_self, ite_true] at rest ⊢
        omega
      · have current := paid term List.mem_cons_self trivialSkill
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, List.mem_cons,
          Ne.symm trivialSkill, false_or] at rest ⊢
        omega
  refine Nat.le_trans strong (Nat.add_le_add_left ?_ _)
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- Some skill of the organization has to learn each decision that the repertoire demands. -/
private theorem decision_is_learned {organization : Organization limits} {decision : Installation.Key limits}
    {fresh : Term limits → List (Installation.Key limits)}
    (covers : ∀ term ∈ organization.vertices, Demands term decision →
      (∃ key ∈ fresh term, key.withoutDestinations = decision) ∨
        ∃ prior ∈ (organization.ancestors term).procedures, Demands prior decision)
    {term : Term limits} (vertex : term ∈ organization.vertices) (demanded : Demands term decision) :
    ∃ source ∈ organization.vertices, ∃ key ∈ fresh source, key.withoutDestinations = decision := by
  generalize size : (organization.ancestors term).procedures.length = bound
  induction bound using Nat.strongRecOn generalizing term with
  | ind bound smaller =>
    rcases covers term vertex demanded with found | ⟨prior, known, demandedBefore⟩
    · exact ⟨term, vertex, found⟩
    · have before := (organization.mem_ancestors prior term).mp known
      refine smaller _ ?_ (organization.ends _ _ before).1 demandedBefore rfl
      have distinct : (prior :: (organization.ancestors prior).procedures).Nodup :=
        List.nodup_cons.mpr ⟨fun same => organization.irrefl _ ((organization.mem_ancestors _ _).mp same),
          organization.nodup.filter _⟩
      have included : prior :: (organization.ancestors prior).procedures ⊆
          (organization.ancestors term).procedures := by
        intro item member
        rcases List.mem_cons.mp member with rfl | earlier
        · exact known
        · exact (organization.mem_ancestors _ _).mpr
            (organization.trans _ _ _ ((organization.mem_ancestors _ _).mp earlier) before)
      have shorter := distinct.length_le_of_subset included
      rw [size] at shorter
      exact shorter

/-- The total effort binds every distinct decision of the repertoire at least once. A good order
can save the second binding of a shared decision and never the first. -/
theorem Prepares.investment_ge_decisions {prices : Weights} {capacity : Nat}
    {organization : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation)
    (decisions : List (Installation.Key limits)) (distinct : decisions.Nodup)
    (demanded : ∀ decision ∈ decisions, ∃ term ∈ organization.vertices, Demands term decision) :
    prices.bind * (decisions.map Installation.Key.weight).sum ≤ preparation.investment := by
  classical
  obtain ⟨_, effort, learned, rfl⟩ := prepared
  let fresh (term : Term limits) : List (Installation.Key limits) :=
    if member : term ∈ organization.vertices then
      Installation.unmastered (organization.ancestors term).procedures (learned term member).choose else []
  have paid : ∀ term ∈ organization.vertices,
      prices.bind * Installation.weight (fresh term) ≤ effort term := by
    intro term member
    obtain ⟨work, _, _, total⟩ := (learned term member).choose_spec
    simp only [fresh, dite_eq_left member]
    exact Nat.le_trans (Nat.le_add_left _ work) (Nat.le_of_eq total.symm)
  have found : ∀ decision ∈ decisions, ∃ key ∈ organization.vertices.flatMap fresh,
      key.withoutDestinations = decision := by
    intro decision listed
    obtain ⟨term, vertex, demands⟩ := demanded decision listed
    obtain ⟨source, known, key, keyed, same⟩ := decision_is_learned (fresh := fresh) (by
      intro term member demands
      obtain ⟨_, _, derives, _⟩ := (learned term member).choose_spec
      simpa only [fresh, dite_eq_left member] using
        unmastered_covers (derives.demands_covered rfl demands)) vertex demands
    exact ⟨key, List.mem_flatMap.mpr ⟨source, known, keyed⟩, same⟩
  have bounded : ∀ terms : List (Term limits), (∀ term ∈ terms, term ∈ organization.vertices) →
      prices.bind * Installation.weight (terms.flatMap fresh) ≤ (terms.map effort).sum := by
    intro terms vertices
    induction terms with
    | nil => simp
    | cons term terms ih =>
      have rest := ih fun prior member => vertices prior (List.mem_cons_of_mem _ member)
      have first := paid term (vertices term List.mem_cons_self)
      have split := Nat.mul_le_mul_left prices.bind
        (Installation.weight_append_le (fresh term) (terms.flatMap fresh))
      rw [Nat.mul_add] at split
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      omega
  rw [preparationCharge_investment]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (sum_le_of_covered distinct found))
    (bounded _ fun _ member => member)

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {representations baselineRepresentations :
    ∀ tag, Representation (tasks tag) (Board limits) (Board limits)} {standard : Standard Input}

/-- A dominating organization has at most one skill per tick in the total effort of any
baseline preparation, plus one trivial skill. -/
theorem DominatesAt.vertex_count_le {prices : Weights} {capacity : Nat}
    {candidate baseline : Organization limits} {baselinePreparation : SkillCost}
    (dominates : DominatesAt representations baselineRepresentations standard prices capacity candidate baseline)
    (achieved : Achieves baselineRepresentations standard prices capacity baseline baselinePreparation) :
    candidate.vertices.length ≤ baselinePreparation.investment / prices.tick + 1 := by
  obtain ⟨_, preparation, prepared, within⟩ := dominates _ achieved
  have paid := Nat.le_trans prepared.investment_ge_vertices (Nat.add_le_add_right within.1 _)
  rw [← Nat.add_div_right _ prices.positive.1]
  apply (Nat.le_div_iff_mul_le prices.positive.1).mpr
  rw [Nat.mul_comm]
  exact paid

end Family

end Ink.Control.DAG
