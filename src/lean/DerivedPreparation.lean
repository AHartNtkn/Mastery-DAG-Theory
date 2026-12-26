import SkillModel

/-! Attainable preparation under a fixed study peak cap on a supplied repertoire. -/

set_option autoImplicit false

namespace SkillModel.DerivedPreparation

variable {Display Program Key : Type}
  {computation : Computation Display Program Key} {weights : Weights}
  {repertoire larger : MasteryState Program} {cap higher : Nat}
  {first second state : MasteryState Program} {program prior target firstProgram secondProgram : Program}

/-- A supplied, unmastered program can be studied if its outline fits the cap. -/
def FeasibleStep (computation : Computation Display Program Key) (weights : Weights)
    (repertoire : MasteryState Program) (cap : Nat)
    (mastered : MasteryState Program) (program : Program) : Prop :=
  repertoire program ∧ ¬ mastered program ∧ Fits computation weights mastered program cap

/-- A state is reachable by finitely many feasible study steps from empty mastery. -/
abbrev Reachable (computation : Computation Display Program Key) (weights : Weights)
    (repertoire : MasteryState Program) (cap : Nat) (mastered : MasteryState Program) : Prop :=
  Attain (FeasibleStep computation weights repertoire cap) mastered

theorem reachable_mono (included : ∀ item, repertoire item → larger item)
    (wider : cap ≤ higher) (reached : Reachable computation weights repertoire cap state) :
    Reachable computation weights larger higher state := by
  induction reached with
  | start => exact .start
  | step _ ready earlier =>
    exact .step earlier ⟨included _ ready.1, ready.2.1, Nat.le_trans ready.2.2 wider⟩

theorem reachable_union (left : Reachable computation weights repertoire cap first)
    (right : Reachable computation weights repertoire cap second) :
    Reachable computation weights repertoire cap (fun item => first item ∨ second item) := by
  classical
  induction right with
  | start => simpa only [or_false] using left
  | @step state program _ ready replayed =>
    by_cases already : first program
    · have unchanged : (fun item => first item ∨ gain state program item) =
          (fun item => first item ∨ state item) := by
        funext item
        apply propext
        constructor
        · rintro (known | known | rfl)
          · exact .inl known
          · exact .inr known
          · exact .inl already
        · exact Or.imp id Or.inl
      rw [unchanged]
      exact replayed
    · have next : FeasibleStep computation weights repertoire cap
          (fun item => first item ∨ state item) program :=
        ⟨ready.1, fun known => known.elim already ready.2.1,
          Nat.le_trans (measure_antitone computation weights
            (fun _ => Or.inr) (computation.outline program)).2 ready.2.2⟩
      have merged : gain (fun item => first item ∨ state item) program =
          (fun item => first item ∨ gain state program item) := by
        funext item
        exact propext or_assoc
      rw [← merged]
      exact .step replayed next

/-- A reachable program was first acquired in a reachable subset omitting it. -/
theorem acquisition (reached : Reachable computation weights repertoire cap state)
    (known : state program) :
    ∃ earlier, Reachable computation weights repertoire cap earlier ∧
      (∀ item, earlier item → state item) ∧ FeasibleStep computation weights repertoire cap earlier program := by
  induction reached with
  | start => exact known.elim
  | @step state lesson reached ready ih =>
    rcases known with known | rfl
    · obtain ⟨earlier, reachable, subset, step⟩ := ih known
      exact ⟨earlier, reachable, fun item member => .inl (subset item member), step⟩
    · exact ⟨state, reached, fun _ => Or.inl, ready⟩

/-- At a reachable state, a fresh program is feasible exactly when the enlarged state is reachable. -/
theorem feasibleStep_iff_gain_reachable (reached : Reachable computation weights repertoire cap state)
    (fresh : ¬ state program) :
    FeasibleStep computation weights repertoire cap state program ↔
      Reachable computation weights repertoire cap (gain state program) := by
  constructor
  · exact Attain.step reached
  · intro enlarged
    obtain ⟨earlier, _, subset, ready⟩ := acquisition enlarged (.inr rfl)
    have grows (item : Program) (known : earlier item) : state item := by
      rcases subset item known with present | rfl
      · exact present
      · exact (ready.2.1 known).elim
    exact ⟨ready.1, fresh,
      Nat.le_trans (measure_antitone computation weights grows
        (computation.outline program)).2 ready.2.2⟩

private theorem reachable_restrict (reached : Reachable computation weights repertoire cap state)
    (included : ∀ item, state item → larger item) :
    Reachable computation weights (fun item => repertoire item ∧ larger item) cap state := by
  induction reached with
  | start => exact .start
  | step _ ready ih =>
    exact .step (ih (fun item known => included item (.inl known)))
      ⟨⟨ready.1, included _ (.inr rfl)⟩, ready.2⟩

/-- A compulsory earlier program is distinct from the reachable target and belongs
to every reachable mastery state containing that target. -/
def Unavoidable (computation : Computation Display Program Key) (weights : Weights)
    (repertoire : MasteryState Program) (cap : Nat) (prior target : Program) : Prop :=
  prior ≠ target ∧
    (∃ mastered, Reachable computation weights repertoire cap mastered ∧ mastered target) ∧
    ∀ mastered, Reachable computation weights repertoire cap mastered →
      mastered target → mastered prior

/-- A compulsory earlier program is exactly a distinct program whose removal
makes a reachable target unreachable. -/
theorem unavoidable_iff_unreachable_without :
    Unavoidable computation weights repertoire cap prior target ↔
      prior ≠ target ∧
        (∃ mastered, Reachable computation weights repertoire cap mastered ∧ mastered target) ∧
        ¬ ∃ mastered, Reachable computation weights
          (fun item => repertoire item ∧ item ≠ prior) cap mastered ∧ mastered target := by
  constructor
  · rintro ⟨distinct, attainable, unavoidable⟩
    refine ⟨distinct, attainable, ?_⟩
    rintro ⟨mastered, reached, known⟩
    have hasPrior := unavoidable mastered (reachable_mono (fun _ member => member.1)
      (Nat.le_refl _) reached) known
    obtain ⟨_, _, _, ready⟩ := acquisition reached hasPrior
    exact ready.1.2 rfl
  · rintro ⟨distinct, attainable, blocked⟩
    refine ⟨distinct, attainable, fun mastered reached known => ?_⟩
    apply Classical.byContradiction
    intro absent
    exact blocked ⟨mastered, reachable_restrict reached (fun item member same =>
      absent (same ▸ member)), known⟩

private theorem reachable_separates (attainable : ∃ mastered,
    Reachable computation weights repertoire cap mastered ∧ mastered firstProgram)
    (same : ∀ mastered, Reachable computation weights repertoire cap mastered →
      (mastered firstProgram ↔ mastered secondProgram)) : firstProgram = secondProgram := by
  obtain ⟨mastered, reached, known⟩ := attainable
  obtain ⟨earlier, reachedEarlier, _, ready⟩ := acquisition reached known
  have next := Attain.step reachedEarlier ready
  rcases (same _ next).mp (.inr rfl) with knownEarlier | equal
  · exact (ready.2.1 ((same _ reachedEarlier).mpr knownEarlier)).elim
  · exact equal.symm

/-- On finite reachable support, a DAG represents all attainable preparations
exactly when the reachable states are closed under binary intersection. -/
theorem exists_dag_iff_intersection_closed {vertices : List Program}
    (nodup : vertices.Nodup)
    (support : ∀ item, item ∈ vertices ↔
      ∃ mastered, Reachable computation weights repertoire cap mastered ∧ mastered item) :
    (∀ left right, Reachable computation weights repertoire cap left →
      Reachable computation weights repertoire cap right →
      Reachable computation weights repertoire cap (fun item => left item ∧ right item)) ↔
    ∃ dag : MasteryDAG Program, dag.vertices = vertices ∧
      ∀ mastered, Ideal dag mastered ↔ Reachable computation weights repertoire cap mastered := by
  classical
  constructor
  · intro inter
    have supported (mastered) (reached : Reachable computation weights repertoire cap mastered) :
        ∀ item, mastered item → item ∈ vertices :=
      fun item known => (support item).mpr ⟨mastered, reached, known⟩
    have cover (items : List Program) (inside : ∀ item ∈ items, item ∈ vertices) :
        ∃ mastered, Reachable computation weights repertoire cap mastered ∧
          ∀ item ∈ items, mastered item := by
      induction items with
      | nil => exact ⟨_, .start, fun _ member => (List.not_mem_nil member).elim⟩
      | cons head tail ih =>
        obtain ⟨left, reachableLeft, known⟩ := (support head).mp (inside head (by simp))
        obtain ⟨right, reachableRight, coversTail⟩ :=
          ih (fun item member => inside item (List.mem_cons_of_mem _ member))
        refine ⟨_, reachable_union reachableLeft reachableRight, ?_⟩
        intro item member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact .inl known
        · exact .inr (coversTail item inTail)
    obtain ⟨top, reachedTop, topCovers⟩ := cover vertices (fun _ => id)
    have full : Reachable computation weights repertoire cap (fun item => item ∈ vertices) := by
      rw [← show top = (fun item => item ∈ vertices) from
        funext fun item => propext ⟨supported top reachedTop item, topCovers item⟩]
      exact reachedTop
    apply (exists_dag_iff_idealClosed nodup).mp
    refine ⟨supported, .start, full, ?_, fun _ _ => reachable_union, ?_⟩
    · intro collection allReachable
      let common := fun item => item ∈ vertices ∧ ∀ mastered, collection mastered → mastered item
      have finiteInter (items : List Program) (inside : ∀ item ∈ items, item ∈ vertices) :
          ∃ mastered, Reachable computation weights repertoire cap mastered ∧
            (∀ item, common item → mastered item) ∧
            ∀ item ∈ items, mastered item → common item := by
        induction items with
        | nil =>
          exact ⟨_, full, fun _ known => known.1, fun _ member => (List.not_mem_nil member).elim⟩
        | cons head tail ih =>
          obtain ⟨earlier, reached, contains, agrees⟩ :=
            ih (fun item member => inside item (List.mem_cons_of_mem _ member))
          by_cases inCommon : common head
          · refine ⟨earlier, reached, contains, ?_⟩
            intro item member known
            rcases List.mem_cons.mp member with rfl | inTail
            · exact inCommon
            · exact agrees item inTail known
          · have witness : ∃ mastered, collection mastered ∧ ¬ mastered head := by
              apply Classical.byContradiction
              intro noWitness
              exact inCommon ⟨inside head (by simp), fun mastered member =>
                Classical.byContradiction fun absent => noWitness ⟨mastered, member, absent⟩⟩
            obtain ⟨other, member, absent⟩ := witness
            refine ⟨_, inter _ _ reached (allReachable other member),
              fun item known => ⟨contains item known, known.2 other member⟩, ?_⟩
            intro item listed known
            rcases List.mem_cons.mp listed with rfl | inTail
            · exact (absent known.2).elim
            · exact agrees item inTail known.1
      obtain ⟨mastered, reached, contains, agrees⟩ := finiteInter vertices (fun _ => id)
      have exactState : mastered = common := funext fun item =>
        propext ⟨fun known => agrees item (supported mastered reached item known) known, contains item⟩
      change Reachable computation weights repertoire cap common
      rw [← exactState]
      exact reached
    · intro first firstMember second _ same
      exact reachable_separates ((support first).mp firstMember) same
  · rintro ⟨dag, _, represents⟩ left right reachedLeft reachedRight
    have leftIdeal := (represents left).mpr reachedLeft
    have rightIdeal := (represents right).mpr reachedRight
    exact (represents _).mp ⟨fun item known => leftIdeal.1 item known.1,
      fun prior target before known =>
        ⟨leftIdeal.2 prior target before known.1, rightIdeal.2 prior target before known.2⟩⟩

/-- An exact DAG representation orders precisely the compulsory earlier programs. -/
theorem before_iff_unavoidable {dag : MasteryDAG Program}
    (represents : ∀ mastered, Ideal dag mastered ↔ Reachable computation weights repertoire cap mastered) :
    dag.before prior target ↔ Unavoidable computation weights repertoire cap prior target := by
  constructor
  · intro before
    have vertex := (dag.ends _ _ before).2
    obtain ⟨distinct, forced⟩ := (before_iff_ideal_subset dag vertex).mp before
    exact ⟨distinct, ⟨full dag, (represents _).mp (full_is_ideal dag), vertex⟩,
      fun mastered reached known => forced mastered ((represents _).mpr reached) known⟩
  · rintro ⟨distinct, ⟨mastered, reached, known⟩, forced⟩
    have vertex := ((represents mastered).mpr reached).1 target known
    exact (before_iff_ideal_subset dag vertex).mpr
      ⟨distinct, fun state ideal => forced state ((represents state).mp ideal)⟩

/-- For an edgeless curriculum, load-derived reachability is exactly the compiled
comparison model's peak-bounded study reachability from empty mastery. This
applies to Ink by instantiating the computation with the Ink machine. -/
theorem reachable_iff_comparison_reach
    {Cue Tag Entrant : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Contracts.Task (Input tag) (Output tag)}
    (curriculum : Curriculum Program Cue)
    (edgeless : ∀ first second, ¬ curriculum.before first second)
    (cueOf : Tag → Cue) (ports : ∀ tag, Contracts.Port (tasks tag) Display Display)
    (entry : Entrant) :
    let ops := Contracts.compile (toPortCandidate computation weights curriculum cueOf ports
      (fun (_ : Entrant) (_ : Program) => False))
    Reachable computation weights (fun item => item ∈ curriculum.vertices) cap state ↔
      Comparison.Reach SkillCost.orderedCost SkillCost.peakBound ops entry cap state := by
  dsimp only
  constructor
  · intro reached
    unfold Comparison.Reach
    induction reached with
    | start => exact .start
    | @step mastered program reached ready ih =>
      have ideal : Ideal curriculum.toMasteryDAG mastered :=
        ⟨fun item known => by
          obtain ⟨_, _, _, step⟩ := acquisition reached known
          exact step.1, fun first second before => (edgeless first second before).elim⟩
      have front : Front curriculum.toMasteryDAG mastered program :=
        ⟨ready.1, ready.2.1, fun prior before => (edgeless prior program before).elim⟩
      exact .step ih ⟨program, SkillCost.studyCharge (study computation weights mastered program),
        ready.2.2, front,
        (exact_toPortCandidate_learn computation weights curriculum cueOf ports _).mpr
          ⟨_, ⟨ideal, front, rfl, rfl⟩, rfl⟩⟩
  · intro reached
    unfold Comparison.Reach at reached
    induction reached with
    | start => exact .start
    | step _ transition ih =>
      obtain ⟨program, charge, fits, _, learned⟩ := transition
      obtain ⟨_, ⟨_, front, rfl, rfl⟩, rfl⟩ :=
        (exact_toPortCandidate_learn computation weights curriculum cueOf ports _).mp learned
      exact .step ih ⟨front.1, front.2.1, fits⟩

end SkillModel.DerivedPreparation
