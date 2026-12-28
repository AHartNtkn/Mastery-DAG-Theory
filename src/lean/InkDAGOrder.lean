import InkDAG

/-! A skill that can be learned from some prerequisites can be learned from more at
no greater effort, so strengthening a prerequisite order costs nothing. -/

set_option autoImplicit false

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits} {baseline candidate : Organization limits}

/-- A way of learning can be matched skill by skill in another organization of the same vertices. -/
theorem Prepares.of_efforts {learning : Learning} (prepared : Prepares baseline learning)
    (sameVertices : candidate.vertices = baseline.vertices)
    (matched : ∀ term ∈ baseline.vertices, ∀ effort, LearnsAt (baseline.ancestors term) term effort →
      ∃ lower, LearnsAt (candidate.ancestors term) term lower ∧ lower ≤ effort) :
    ∃ replacement, Prepares candidate replacement ∧ replacement.le learning := by
  classical
  obtain ⟨effort, learned, rfl⟩ := prepared
  let lower (term : Term limits) : Nat :=
    if member : term ∈ baseline.vertices then
      (matched term member _ (learned term member)).choose else 0
  have spec (term : Term limits) (member : term ∈ baseline.vertices) :
      LearnsAt (candidate.ancestors term) term (lower term) ∧ lower term ≤ effort term := by
    simpa only [lower, dite_eq_left member] using (matched term member _ (learned term member)).choose_spec
  refine ⟨_, ⟨lower, fun term member => (spec term (sameVertices ▸ member)).1, rfl⟩, ?_⟩
  have below := learning_le (organization := baseline) (effort := lower) (other := effort)
    fun term member => (spec term member).2
  simpa only [Organization.learning, sameVertices] using below

/-- Strengthening prerequisites on the same skills keeps every way of learning them. -/
theorem Prepares.of_stronger_order {learning : Learning} (prepared : Prepares baseline learning)
    (sameVertices : candidate.vertices = baseline.vertices)
    (strengthens : ∀ ⦃earlier later⦄, baseline.before earlier later → candidate.before earlier later) :
    Prepares candidate learning := by
  obtain ⟨effort, learned, rfl⟩ := prepared
  refine ⟨effort, fun term member => (learned term (sameVertices ▸ member)).mono fun prior known =>
    (candidate.mem_ancestors prior term).mpr (strengthens ((baseline.mem_ancestors prior term).mp known)), ?_⟩
  simp only [Organization.learning, sameVertices]

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {content : Content Input Output} {presentation : Presentation limits tasks content}

/-- What an organization teaches, and the steps of carrying it out, depend on its skills alone.
Learning in another order cannot change how a problem is done. -/
theorem CarriesOut.of_same_vertices {allowance : Allowance Input}
    (carries : CarriesOut presentation baseline allowance)
    (sameVertices : candidate.vertices = baseline.vertices) :
    CarriesOut presentation candidate allowance := by
  have sameMemory (entry : Term limits) : candidate.memory entry = baseline.memory entry :=
    congrArg (fun terms => (⟨terms, some entry⟩ : Memory limits)) sameVertices
  have performs {Given Answer : Type} {task : Task Given Answer}
      {representation : Representation task (Board limits) (Board limits)} {entry : Term limits}
      (done : Performs representation baseline entry) : Performs representation candidate entry :=
    ⟨sameVertices ▸ done.1, sameMemory entry ▸ done.2⟩
  have takes {Given Answer : Type} {task : Task Given Answer}
      {representation : Representation task (Board limits) (Board limits)} {entry : Term limits}
      {input : Given} {output : Answer} {steps : Nat}
      (taken : Takes representation candidate entry input output steps) :
      Takes representation baseline entry input output steps := by
    simpa only [Takes, sameMemory] using taken
  have totals {Item : Type} {first second : Item → Nat → Prop}
      (each : ∀ item steps, first item steps → second item steps) :
      ∀ items total, Totals first items total → Totals second items total := by
    intro items
    induction items with
    | nil => exact fun _ same => same
    | cons item items ih =>
      rintro _ ⟨one, rest, cost, later, rfl⟩
      exact ⟨one, rest, each _ _ cost, ih _ later, rfl⟩
  obtain ⟨method, within⟩ := carries
  refine ⟨⟨method.solve, fun tag => performs (method.solves tag), method.fromHome, method.toHome,
    fun kind other different used => performs (method.leavesHome kind other different used),
    fun kind other different used => performs (method.returns kind other different used)⟩, ?_⟩
  rintro tag input steps ⟨output, before, during, after, arrives, solved, departs, total⟩
  exact within tag input steps ⟨output, before, during, after,
    totals (fun _ _ => Or.imp id fun ⟨different, taken⟩ => ⟨different, takes taken⟩) _ _ arrives, takes solved,
    totals (fun _ _ => Or.imp id fun ⟨different, taken⟩ => ⟨different, takes taken⟩) _ _ departs, total⟩

/-- On the same skills, stronger prerequisites weakly dominate. The verdict therefore does not
show that an added prerequisite is worth requiring, which is what `Justified` asks. -/
theorem dominates_of_stronger_order (sameVertices : candidate.vertices = baseline.vertices)
    (strengthens : ∀ ⦃earlier later⦄, baseline.before earlier later → candidate.before earlier later) :
    Dominates presentation presentation candidate baseline := by
  rintro budget ⟨⟨learning, prepared, within⟩, carries⟩
  exact ⟨⟨learning, prepared.of_stronger_order sameVertices strengthens, within⟩,
    carries.of_same_vertices sameVertices⟩

end Ink.Control.DAG
