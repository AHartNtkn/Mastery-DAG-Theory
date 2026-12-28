import InkControlPruning
import InkDAG

/-! A skill that can be learned from some prerequisites can be learned from more at
no greater effort, so strengthening a prerequisite order costs nothing. -/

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

/-- A study derivation retains its decisions and charges when the earlier and resulting
memories and the entry scope grow. -/
theorem Derives.mono {prices : Weights} {mode : Mode} {learned : List (Installation.Key limits)}
    {work peak : Nat}
    {earlier resulting largerEarlier largerResulting : Memory limits}
    (derives : Derives prices earlier resulting mode scope term learned work peak)
    (earlierIncluded : earlier.procedures ⊆ largerEarlier.procedures)
    (resultingIncluded : resulting.procedures ⊆ largerResulting.procedures)
    (scopeIncluded : ∀ ⦃board⦄, scope board → largerScope board) :
    Derives prices largerEarlier largerResulting mode largerScope term learned work peak := by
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

/-- More mastery never forces more effort on a learner, who may leave it unused. The least
effort of learning a skill can only fall. -/
theorem LearnsAt.mono {prices : Weights} {fewer more : Memory limits} {effort : Nat}
    (learns : LearnsAt prices fewer term effort) (included : fewer.procedures ⊆ more.procedures) :
    ∃ lower, LearnsAt prices more term lower ∧ lower ≤ effort := by
  obtain ⟨learned, work, peak, derives, rfl⟩ := learns
  have resulting : (install fewer term).procedures ⊆ (install more term).procedures :=
    List.cons_subset_cons _ included
  exact ⟨_, ⟨learned, work, peak, derives.mono included resulting (fun _ completed => completed.mono resulting), rfl⟩,
    Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Installation.weight_mono (Installation.unmastered_subset included learned))) _⟩

/-- Only the set of mastered procedures matters to the effort of learning. -/
theorem LearnsAt.of_same_procedures {prices : Weights} {first second : Memory limits} {effort : Nat}
    (learns : LearnsAt prices first term effort)
    (same : ∀ prior, prior ∈ first.procedures ↔ prior ∈ second.procedures) :
    LearnsAt prices second term effort := by
  have forward : first.procedures ⊆ second.procedures := fun prior => (same prior).mp
  have backward : second.procedures ⊆ first.procedures := fun prior => (same prior).mpr
  obtain ⟨learned, work, peak, derives, rfl⟩ := learns
  have resulting : (install first term).procedures ⊆ (install second term).procedures :=
    List.cons_subset_cons _ forward
  refine ⟨learned, work, peak, derives.mono forward resulting (fun _ completed => completed.mono resulting), ?_⟩
  rw [Nat.le_antisymm (Installation.weight_mono (Installation.unmastered_subset forward learned))
    (Installation.weight_mono (Installation.unmastered_subset backward learned))]

end Ink.Control.Study

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits} {prices : Weights} {capacity : Nat} {baseline candidate : Organization limits}

/-- A preparation can be matched skill by skill in another organization of the same vertices. -/
theorem Prepares.of_efforts {preparation : SkillCost}
    (prepared : Prepares prices capacity baseline preparation)
    (sameVertices : candidate.vertices = baseline.vertices)
    (matched : ∀ term ∈ baseline.vertices, ∀ effort, LearnsAt prices (baseline.ancestors term) term effort →
      ∃ lower, LearnsAt prices (candidate.ancestors term) term lower ∧ lower ≤ effort) :
    ∃ replacement, Prepares prices capacity candidate replacement ∧ SkillCost.le replacement preparation := by
  classical
  obtain ⟨fits, effort, learned, rfl⟩ := prepared
  let lower (term : Term limits) : Nat :=
    if member : term ∈ baseline.vertices then
      (matched term member _ (learned term member)).choose else 0
  have spec (term : Term limits) (member : term ∈ baseline.vertices) :
      LearnsAt prices (candidate.ancestors term) term (lower term) ∧ lower term ≤ effort term := by
    simpa only [lower, dite_eq_left member] using (matched term member _ (learned term member)).choose_spec
  refine ⟨_, ⟨sameVertices ▸ fits, lower, fun term member => (spec term (sameVertices ▸ member)).1, rfl⟩, ?_⟩
  have below := preparationCharge_le (organization := baseline) (effort := lower) (other := effort)
    fun term member => (spec term member).2
  simpa only [preparationCharge, sameVertices] using below

/-- Strengthening prerequisites on the same skills matches every preparation at no greater cost. -/
theorem Prepares.of_stronger_order {preparation : SkillCost}
    (prepared : Prepares prices capacity baseline preparation)
    (sameVertices : candidate.vertices = baseline.vertices)
    (strengthens : ∀ ⦃earlier later⦄, baseline.before earlier later → candidate.before earlier later) :
    ∃ replacement, Prepares prices capacity candidate replacement ∧ SkillCost.le replacement preparation :=
  prepared.of_efforts sameVertices fun term _ _ learns => learns.mono fun prior known =>
    (candidate.mem_ancestors prior term).mpr (strengthens ((baseline.mem_ancestors prior term).mp known))

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits)}
  {standard : Standard Input}

/-- What an organization teaches depends on its skills, whatever their order. -/
theorem Teaches.of_same_vertices (teaches : Teaches representations standard baseline)
    (sameVertices : candidate.vertices = baseline.vertices) :
    Teaches representations standard candidate := by
  intro tag
  obtain ⟨entry, known, performs⟩ := teaches tag
  have sameMemory : candidate.memory entry = baseline.memory entry :=
    congrArg (fun terms => (⟨terms, some entry⟩ : Memory limits)) sameVertices
  exact ⟨entry, sameVertices ▸ known, sameMemory ▸ performs⟩

variable {content : Content Input Output} {presentation : Presentation limits tasks content}

theorem TeachesIn.of_same_vertices (teaches : TeachesIn presentation standard baseline)
    (sameVertices : candidate.vertices = baseline.vertices) :
    TeachesIn presentation standard candidate :=
  ⟨teaches.1.of_same_vertices sameVertices, fun kind other different =>
    ⟨(teaches.2 kind other different).1.of_same_vertices sameVertices,
      (teaches.2 kind other different).2.of_same_vertices sameVertices⟩⟩

/-- On the same skills, stronger prerequisites weakly dominate. The verdict therefore does not
show that an added prerequisite is worth requiring, which is what `Justified` asks. -/
theorem dominates_of_stronger_order (sameVertices : candidate.vertices = baseline.vertices)
    (strengthens : ∀ ⦃earlier later⦄, baseline.before earlier later → candidate.before earlier later) :
    Dominates presentation presentation standard capacity candidate baseline := by
  rintro prices budget ⟨teaches, preparation, prepared, within⟩
  obtain ⟨replacement, replacementPrepared, below⟩ := prepared.of_stronger_order sameVertices strengthens
  exact ⟨teaches.of_same_vertices sameVertices, replacement, replacementPrepared,
    SkillCost.orderedCost.le_trans below within⟩

end Ink.Control.DAG
