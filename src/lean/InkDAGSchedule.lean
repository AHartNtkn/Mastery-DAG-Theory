import InkControlPruning
import InkDAG

/-! Study outlines certified from prerequisites remain valid when more terms
are acquired. Each linear extension realizes the same pooled installation
charge by paying the increase in installed weight at every acquisition. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel

variable {limits : Limits} {smaller larger : Memory limits}
  {scope largerScope : Scope limits} {term : Term limits}

private theorem After.mono (included : smaller.procedures ⊆ larger.procedures)
    (scopeIncluded : ∀ ⦃board⦄, scope board → largerScope board) {reply : Bool} {board : Board limits}
    (reached : After smaller scope term reply board) : After larger largerScope term reply board := by
  obtain ⟨input, inScope, ran⟩ := reached
  exact ⟨input, scopeIncluded inScope, ran.mono included⟩

private theorem SweepHead.mono (included : smaller.procedures ⊆ larger.procedures)
    (scopeIncluded : ∀ ⦃board⦄, scope board → largerScope board) {sensor : Sensor limits}
    {board : Board limits} (reached : SweepHead smaller scope sensor term board) :
    SweepHead larger largerScope sensor term board := by
  induction reached with
  | entry inScope => exact .entry (scopeIncluded inScope)
  | advance _ sees ran previous => exact .advance previous sees (ran.mono included)

private theorem ArmScope.mono (scopeIncluded : ∀ ⦃board⦄, scope board → largerScope board)
    {field : Field limits} {cases : Cases field}
    {arms : {observed // observed ∈ cases.samples} → Term limits} {board : Board limits}
    (reached : ArmScope scope cases arms term board) : ArmScope largerScope cases arms term board :=
  ⟨scopeIncluded reached.1, reached.2⟩

/-- Acquiring additional procedures retains every entry board with a completed run. -/
theorem Completed.mono (included : smaller.procedures ⊆ larger.procedures) {input : Board limits}
    (completed : Completed smaller term input) : Completed larger term input := by
  obtain ⟨output, reply, ran⟩ := completed
  exact ⟨output, reply, ran.mono included⟩

/-- A study derivation retains its charge when the earlier and resulting
memories and the entry scope grow. -/
theorem Derives.mono {prices : Weights} {mode : Mode} {work peak : Nat}
    {earlier resulting largerEarlier largerResulting : Memory limits}
    (derives : Derives prices earlier resulting mode scope term work peak)
    (earlierIncluded : earlier.procedures ⊆ largerEarlier.procedures)
    (resultingIncluded : resulting.procedures ⊆ largerResulting.procedures)
    (scopeIncluded : ∀ ⦃board⦄, scope board → largerScope board) :
    Derives prices largerEarlier largerResulting mode largerScope term work peak := by
  induction derives generalizing largerScope with
  | stop => exact .stop
  | decline => exact .decline
  | move _ liftTail =>
    exact .move (liftTail (fun _ ⟨input, inScope, moved⟩ => ⟨input, scopeIncluded inScope, moved⟩))
  | lookup _ liftTail =>
    exact .lookup (liftTail (fun _ ⟨input, inScope, filled⟩ => ⟨input, scopeIncluded inScope, filled⟩))
  | occupied _ liftTail =>
    exact .occupied (liftTail (fun _ ⟨inScope, sees⟩ => ⟨scopeIncluded inScope, sees⟩))
  | branch allowed _ liftArms =>
    exact .branch allowed (fun arm member => liftArms arm member (fun _ reached => reached.mono scopeIncluded))
  | sweep _ _ liftBody liftTail =>
    exact .sweep
      (liftBody (fun _ ⟨head, sees⟩ => ⟨head.mono resultingIncluded scopeIncluded, sees⟩))
      (liftTail (fun _ ⟨head, misses⟩ => ⟨head.mono resultingIncluded scopeIncluded, misses⟩))
  | «recall» allowed => exact .recall allowed
  | call known _ _ _ liftCallee liftSuccess liftDecline =>
    exact .call (earlierIncluded known) (liftCallee scopeIncluded)
      (liftSuccess (fun _ reached => reached.mono resultingIncluded scopeIncluded))
      (liftDecline (fun _ reached => reached.mono resultingIncluded scopeIncluded))
  | reuse invoked known _ _ liftOutline liftTail =>
    obtain ⟨board, inScope⟩ := invoked
    exact .reuse ⟨board, scopeIncluded inScope⟩ (earlierIncluded known) (liftOutline scopeIncluded)
      (liftTail (fun _ reached => reached.mono resultingIncluded scopeIncluded))

end Ink.Control.Study

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits} {organization : Organization limits} {prices : Weights} {capacity : Nat}

private theorem study_fold_add (terms : List (Term limits)) (effort : Term limits → Effort)
    (base extra : SkillCost) :
    (terms.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total) base).add extra =
      terms.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total) (base.add extra) := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    simp only [List.foldr_cons]
    exact (SkillCost.orderedCost.add_assoc (SkillCost.studyCharge (effort term)) _ extra).trans
      (congrArg (SkillCost.add (SkillCost.studyCharge (effort term))) ih)

private noncomputable def unpaidInstallation (prices : Weights) (studied remaining : List (Term limits)) :
    SkillCost :=
  ⟨prices.bind * (Installation.weight (studied ++ remaining) - Installation.weight studied), 0, 0, 0, 0⟩

private theorem schedule_remaining {effort : Term limits → Effort}
    (entryKnown : organization.entry ∈ organization.dag.vertices) (fits : Fits capacity organization.memory)
    (certified : ∀ term ∈ organization.dag.vertices,
      let earlier := organization.ancestors term
      let resulting := install earlier term
      Derives prices earlier resulting .study (Completed resulting term) term (effort term).work (effort term).live)
    {studied remaining : List (Term limits)}
    (enumerates : (studied ++ remaining).Perm organization.dag.vertices)
    (ordered : (studied ++ remaining).Pairwise (fun earlier later => ¬ organization.dag.before later earlier)) :
    Schedule prices capacity (· ∈ organization.dag.vertices) ⟨studied.reverse, none⟩
      (remaining.map StudyStep.acquire ++ [.link organization.entry])
      ⟨(studied ++ remaining).reverse, some organization.entry⟩
      ((remaining.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
        (linkCharge prices)).add (unpaidInstallation prices studied remaining)) := by
  induction remaining generalizing studied with
  | nil =>
    simp only [List.append_nil, List.map_nil, List.nil_append, List.foldr_nil] at *
    have known : organization.entry ∈ studied.reverse := List.mem_reverse.mpr (enumerates.mem_iff.mpr entryKnown)
    have link := Learns.link (prices := prices) (capacity := capacity)
      (permits := (· ∈ organization.dag.vertices)) (before := ⟨studied.reverse, none⟩) known (by simp)
    have paid : unpaidInstallation prices studied [] = SkillCost.zero := by
      simp [unpaidInstallation, SkillCost.zero]
    rw [paid]
    exact Schedule.next link Schedule.done
  | cons term tail liftTail =>
    have inRemaining : term ∈ term :: tail := List.mem_cons_self
    have permitted := enumerates.mem_iff.mp (List.mem_append_right studied inRemaining)
    have distinct := enumerates.nodup_iff.mpr organization.dag.nodup
    have fresh : term ∉ studied.reverse := fun prior =>
      (List.nodup_append.mp distinct).2.2 term (List.mem_reverse.mp prior) term inRemaining rfl
    let before : Memory limits := ⟨studied.reverse, none⟩
    have ancestorIncluded : (organization.ancestors term).procedures ⊆ before.procedures := by
      intro prior member
      have prerequisite := (organization.mem_ancestors prior term).mp member
      have listed : prior ∈ studied ++ term :: tail := enumerates.mem_iff.mpr
        (organization.dag.ends prior term prerequisite).1
      rcases List.mem_append.mp listed with inPrefix | inRemaining
      · exact List.mem_reverse.mpr inPrefix
      rcases List.mem_cons.mp inRemaining with same | inTail
      · exact (organization.dag.irrefl term (same ▸ prerequisite)).elim
      have forward := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1
      exact (forward prior inTail prerequisite).elim
    have resultingIncluded : (install (organization.ancestors term) term).procedures ⊆
        (install before term).procedures := by
      intro prior member
      rcases List.mem_cons.mp member with rfl | inherited
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ancestorIncluded inherited)
    have fitsAfter : Fits capacity (install before term) := by
      apply fits.of_subset
      intro acquired member
      rcases List.mem_cons.mp member with rfl | inPrefix
      · exact permitted
      · exact enumerates.mem_iff.mp (List.mem_append_left _ (List.mem_reverse.mp inPrefix))
    have learned := Learns.acquire (before := before) (permits := (· ∈ organization.dag.vertices))
      permitted fresh fitsAfter ((certified term permitted).mono ancestorIncluded resultingIncluded
        (fun _ completed => completed.mono resultingIncluded))
    have separates : (studied ++ [term]) ++ tail = studied ++ term :: tail := by simp
    have later := liftTail (studied := studied ++ [term]) (separates ▸ enumerates) (separates ▸ ordered)
    rw [separates] at later
    have beforeLater : (⟨(studied ++ [term]).reverse, none⟩ : Memory limits) = install before term := by
      simp [before, install, List.reverse_append]
    rw [beforeLater] at later
    have firstWeight :
        Installation.weight (install before term).procedures = Installation.weight (studied ++ [term]) := by
      rw [← beforeLater]
      exact Installation.weight_perm (List.reverse_perm _)
    have priorWeight : Installation.weight before.procedures = Installation.weight studied :=
      Installation.weight_perm (List.reverse_perm _)
    have growing : Installation.weight studied ≤ Installation.weight (studied ++ [term]) :=
      Installation.weight_mono (fun _ member => List.mem_append_left _ member)
    have stillGrowing : Installation.weight (studied ++ [term]) ≤
        Installation.weight (studied ++ term :: tail) := by
      rw [← separates]
      exact Installation.weight_mono (fun _ member => List.mem_append_left _ member)
    have splitWeight : Installation.weight (studied ++ term :: tail) - Installation.weight studied =
        (Installation.weight (studied ++ [term]) - Installation.weight studied) +
          (Installation.weight (studied ++ term :: tail) - Installation.weight (studied ++ [term])) := by
      omega
    have physicalBase : (SkillCost.studyCharge ⟨(effort term).work +
        installationIncrement prices before term, (effort term).live, 0⟩).add
          ((tail.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
            (linkCharge prices)).add (unpaidInstallation prices (studied ++ [term]) tail)) =
        ((List.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
          (linkCharge prices) (term :: tail))).add (unpaidInstallation prices studied (term :: tail)) := by
      simp only [List.foldr_cons, SkillCost.add, SkillCost.studyCharge, unpaidInstallation,
        installationIncrement, firstWeight, priorWeight, separates]
      rw [splitWeight, Nat.mul_add]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [← physicalBase]
    exact .next learned later

/-- Every linear extension studies all vertices at the certified preparation
charge and then installs the standing link. The final memory lists exactly
the organization's vertices. -/
theorem Prepares.schedule_of_linear_extension {preparation : SkillCost} {order : List (Term limits)}
    (prepared : Prepares prices capacity organization preparation)
    (enumerates : order.Perm organization.dag.vertices)
    (ordered : order.Pairwise (fun earlier later => ¬ organization.dag.before later earlier)) :
    Schedule prices capacity (· ∈ organization.dag.vertices) empty
      (order.map StudyStep.acquire ++ [.link organization.entry])
      ⟨order.reverse, some organization.entry⟩ preparation := by
  obtain ⟨entryKnown, fits, effort, certified, rfl⟩ := prepared
  have scheduled := schedule_remaining entryKnown fits certified (studied := [])
    (by simpa only [List.nil_append] using enumerates) (by simpa only [List.nil_append] using ordered)
  have sameCharge := enumerates.foldr_eq'
    (f := fun term total => (SkillCost.studyCharge (effort term)).add total)
    (by intros; simp [SkillCost.add, Nat.add_left_comm, Nat.max_left_comm]) (linkCharge prices)
  have installation : unpaidInstallation prices [] order =
      Installation.charge prices organization.dag.vertices := by
    simp [unpaidInstallation, Installation.charge, Installation.weight_perm enumerates]
  simpa only [empty, List.reverse_nil, List.nil_append, sameCharge, installation,
    study_fold_add, preparationCharge] using scheduled

/-- Strengthening prerequisites while keeping the assessment memory preserves
every certified preparation charge. -/
theorem Prepares.of_stronger_order {baseline candidate : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity baseline preparation)
    (sameMemory : baseline.memory = candidate.memory)
    (strengthens : ∀ ⦃earlier later⦄, baseline.dag.before earlier later → candidate.dag.before earlier later) :
    Prepares prices capacity candidate preparation := by
  obtain ⟨entryKnown, fits, effort, certified, charged⟩ := prepared
  have sameVertices : baseline.dag.vertices = candidate.dag.vertices := congrArg Memory.procedures sameMemory
  have sameEntry : baseline.entry = candidate.entry := Option.some.inj (congrArg Memory.entry sameMemory)
  refine ⟨sameEntry ▸ sameVertices ▸ entryKnown, sameMemory ▸ fits, effort, ?_, ?_⟩
  · intro term member
    have ancestorIncluded : (baseline.ancestors term).procedures ⊆ (candidate.ancestors term).procedures :=
      fun item known => (candidate.mem_ancestors item term).mpr (strengthens ((baseline.mem_ancestors item term).mp known))
    have resultingIncluded : (install (baseline.ancestors term) term).procedures ⊆
        (install (candidate.ancestors term) term).procedures := by
      intro item known
      rcases List.mem_cons.mp known with rfl | ancestor
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ancestorIncluded ancestor)
    exact (certified term (sameVertices.symm ▸ member)).mono ancestorIncluded resultingIncluded
      (fun _ completed => completed.mono resultingIncluded)
  · simpa only [preparationCharge, sameVertices] using charged

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits)}
  {law : Overlap.Law} {footprint : Check Input → Prop}

/-- Each linear extension of a feasible organization realizes the same assessment footprint. -/
theorem Feasible.schedule_of_linear_extension {order : List (Term limits)}
    (feasible : Feasible representations prices law capacity organization footprint)
    (enumerates : order.Perm organization.dag.vertices)
    (ordered : order.Pairwise (fun earlier later => ¬ organization.dag.before later earlier)) :
    ∃ preparation,
      let final : Memory limits := ⟨order.reverse, some organization.entry⟩
      Schedule prices capacity (· ∈ organization.dag.vertices) empty
        (order.map StudyStep.acquire ++ [.link organization.entry]) final preparation ∧
      Solves representations prices law final ∧
      footprint = checks representations prices law final preparation := by
  obtain ⟨preparation, prepared, solves, checked⟩ := feasible
  have same := (List.reverse_perm order).trans enumerates
  exact ⟨preparation, prepared.schedule_of_linear_extension enumerates ordered,
    solves.of_memory_permutation representations (smaller := organization.memory)
      (larger := ⟨order.reverse, some organization.entry⟩) same.symm rfl,
    checked.trans (checks_eq_of_memory_permutation representations (smaller := organization.memory)
      (larger := ⟨order.reverse, some organization.entry⟩) same.symm rfl preparation)⟩

/-- A feasible organization offers its footprint when its vertices are used as a catalog. -/
theorem Feasible.of_organization_in_catalog
    (feasible : Feasible representations prices law capacity organization footprint) :
    Catalog.Feasible representations prices law capacity organization.dag.vertices footprint := by
  obtain ⟨_, enumerates, ordered⟩ := organization.dag.exists_linear_extension
  obtain ⟨_, schedule, solves, checked⟩ := feasible.schedule_of_linear_extension enumerates ordered
  exact ⟨_, _, _, schedule, solves, checked⟩

/-- Strengthening prerequisites with the same assessment memory retains every feasible footprint. -/
theorem Feasible.of_stronger_order {baseline candidate : Organization limits}
    (feasible : Feasible representations prices law capacity baseline footprint)
    (sameMemory : baseline.memory = candidate.memory)
    (strengthens : ∀ ⦃earlier later⦄, baseline.dag.before earlier later → candidate.dag.before earlier later) :
    Feasible representations prices law capacity candidate footprint := by
  obtain ⟨preparation, prepared, solves, checked⟩ := feasible
  exact ⟨preparation, prepared.of_stronger_order sameMemory strengthens, sameMemory ▸ solves, sameMemory ▸ checked⟩

/-- At the same representations and assessment memory, stronger prerequisites weakly dominate. -/
theorem dominates_of_stronger_order {baseline candidate : Organization limits}
    (sameMemory : baseline.memory = candidate.memory)
    (strengthens : ∀ ⦃earlier later⦄, baseline.dag.before earlier later → candidate.dag.before earlier later) :
    Dominates representations representations capacity candidate baseline := by
  intro prices law footprint feasible
  exact ⟨footprint, feasible.of_stronger_order sameMemory strengthens,
    fun point member => ⟨point, member, CheckLe.refl point⟩⟩

end Ink.Control.DAG
