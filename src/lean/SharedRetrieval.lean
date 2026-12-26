import InkReplacement

/-! An external cue relation fixes which mastered programs compete, independently
of the curriculum that supplies the prerequisite order. -/

set_option autoImplicit false

namespace SkillModel

open Comparison Contracts

variable {Program Cue : Type}

/-- A curriculum inherits retrieval from a common relation, restricted to its vertices. -/
def InheritsRetrieval (retrievable : Cue → Program → Prop) (curriculum : Curriculum Program Cue) :
    Prop :=
  ∀ cue program, curriculum.indexed cue program ↔
    program ∈ curriculum.vertices ∧ retrievable cue program

/-- A common retrieval relation exists exactly when the indices agree wherever
two DAGs share a program. Its values outside the union are immaterial. -/
theorem exists_shared_retrieval_iff {Family : Type} (family : Family → Curriculum Program Cue) :
    (∃ retrievable, ∀ candidate, InheritsRetrieval retrievable (family candidate)) ↔
    ∀ first second cue program, program ∈ (family first).vertices →
      program ∈ (family second).vertices →
      ((family first).indexed cue program ↔ (family second).indexed cue program) := by
  constructor
  · rintro ⟨retrievable, inherits⟩ first second cue program inFirst inSecond
    simp only [inherits first cue program, inherits second cue program, inFirst, inSecond, true_and]
  · intro agrees
    refine ⟨fun cue program => ∃ candidate, (family candidate).indexed cue program, ?_⟩
    intro candidate cue program
    constructor
    · intro indexed
      exact ⟨(family candidate).indexed_mem cue program indexed, candidate, indexed⟩
    · rintro ⟨inCandidate, other, indexed⟩
      exact (agrees candidate other cue program inCandidate
        ((family other).indexed_mem cue program indexed)).mpr indexed

variable {retrievable : Cue → Program → Prop} {first second : Curriculum Program Cue}
  {mastered : MasteryState Program}

private theorem mastered_index_iff {curriculum : Curriculum Program Cue}
    (inherits : InheritsRetrieval retrievable curriculum)
    (supported : ∀ program, mastered program → program ∈ curriculum.vertices) (cue : Cue)
    (program : Program) :
    mastered program ∧ curriculum.indexed cue program ↔ mastered program ∧ retrievable cue program := by
  rw [inherits cue program]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, supported program h.1, h.2⟩⟩

/-- The rival repertoire of a supported mastery state depends only on the cue
relation and mastery. The list can retain its curriculum's own vertex order. -/
theorem mem_rivals_iff_retrievable {curriculum : Curriculum Program Cue}
    (inherits : InheritsRetrieval retrievable curriculum)
    (supported : ∀ program, mastered program → program ∈ curriculum.vertices)
    (cue : Cue) (program : Program) :
    program ∈ rivals curriculum cue mastered ↔ mastered program ∧ retrievable cue program :=
  mem_rivals.trans (mastered_index_iff inherits supported cue program)

/-- Common retrieval gives the same available methods and the same assessment
charges at every mastery state supported by both curricula. -/
theorem shared_retrieval_assessment {Display Key : Type}
    (computation : Computation Display Program Key) (weights : Weights)
    (firstAccess : InheritsRetrieval retrievable first)
    (secondAccess : InheritsRetrieval retrievable second)
    (firstSupported : ∀ program, mastered program → program ∈ first.vertices)
    (secondSupported : ∀ program, mastered program → program ∈ second.vertices) (cue : Cue) :
    (∀ method, Available first cue mastered method ↔ Available second cue mastered method) ∧
    rivalCount first cue mastered = rivalCount second cue mastered ∧
    ∀ trace visits, assessCost computation weights first cue mastered trace visits =
      assessCost computation weights second cue mastered trace visits := by
  have access program := (mastered_index_iff firstAccess firstSupported cue program).trans
    (mastered_index_iff secondAccess secondSupported cue program).symm
  have membership program := (mem_rivals_iff_retrievable firstAccess firstSupported cue program).trans
    (mem_rivals_iff_retrievable secondAccess secondSupported cue program).symm
  have count : rivalCount first cue mastered = rivalCount second cue mastered :=
    ((List.perm_ext_iff_of_nodup
      (first.nodup.sublist List.filter_sublist)
      (second.nodup.sublist List.filter_sublist)).mpr membership).length_eq
  exact ⟨fun method => by simp only [Available, access], count,
    fun trace visits => by simp only [assessCost, count]⟩

/-- With the same vertices and strict order, a common retrieval relation gives
identical comparison operations. This preserves every continuation and peak test,
including tests on curricula whose vertex lists have different orders. -/
theorem compile_eq_of_shared_retrieval {Display Key Tag Entrant : Type}
    {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (computation : Computation Display Program Key) (weights : Weights)
    (firstAccess : InheritsRetrieval retrievable first)
    (secondAccess : InheritsRetrieval retrievable second)
    (sameVertices : ∀ program, program ∈ first.vertices ↔ program ∈ second.vertices)
    (sameOrder : ∀ prior program, first.before prior program ↔ second.before prior program)
    (cueOf : Tag → Cue) (final : Tag → Bool) (ports : ∀ tag, Port (tasks tag) Display Display)
    (init : Entrant → MasteryState Program) :
    compile (toPortCandidate computation weights first cueOf final ports init) =
      compile (toPortCandidate computation weights second cueOf final ports init) := by
  classical
  have sameIdeal (state : MasteryState Program) :
      Ideal first.toMasteryDAG state ↔ Ideal second.toMasteryDAG state := by
    simp only [Ideal, sameVertices, sameOrder]
  have sameFront (state : MasteryState Program) (program : Program) :
      Front first.toMasteryDAG state program ↔ Front second.toMasteryDAG state program := by
    simp only [Front, sameVertices, sameOrder]
  have sameFull : full first.toMasteryDAG = full second.toMasteryDAG :=
    funext fun program => propext (sameVertices program)
  have sameCall (state : MasteryState Program) (tag : Tag) (method : Method Program) (input : Input tag) :
      (compile (toPortCandidate computation weights first cueOf final ports init)).call state tag method input =
        (compile (toPortCandidate computation weights second cueOf final ports init)).call state tag method input := by
    apply Option.ext
    intro charge
    simp only [exact_toPortCandidate_call]
    by_cases ideal : Ideal first.toMasteryDAG state
    · have other := (sameIdeal state).mp ideal
      obtain ⟨available, _, assess⟩ := shared_retrieval_assessment computation weights
        firstAccess secondAccess ideal.1 other.1 (cueOf tag)
      simp only [Licensed, ideal, other, true_and, sameFull, available, assess]
    · have other : ¬ Ideal second.toMasteryDAG state := fun h => ideal ((sameIdeal state).mpr h)
      simp only [Licensed, ideal, other, false_and]
  simp only [compile, Ops.mk.injEq]
  exact ⟨rfl, funext fun state => funext fun program => propext (sameFront state program),
    funext fun state => funext fun program => by
      simp only [toPortCandidate, sameIdeal, sameFront],
    funext fun state => funext fun tag => funext fun method => funext fun input =>
      sameCall state tag method input⟩

end SkillModel

namespace Ink

open SkillModel Contracts

variable {limits : Limits}

/-- All open Ink curricula inherit the same board cue relation. -/
theorem openCurriculum_inherits (dag : MasteryDAG (Code limits)) :
    InheritsRetrieval (fun _ _ => True) (openCurriculum dag) := by
  intro cue program
  simp [openCurriculum]

section Comparison

variable {Tag Entrant Observation Continuation : Type}
  {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (weights : Weights) (final : Tag → Bool)
  (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits)) (view : Entrant → Observation)

/-- Compare raw Ink mastery DAGs from empty mastery at the shared open board cue,
over every admitted test for the continuation type. -/
def OpenStrictlyDominates (Continuation : Type) (candidate baseline : MasteryDAG (Code limits)) : Prop :=
  PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := view)
    (toPortCandidate (machine limits) weights (openCurriculum candidate) (fun _ => ()) final ports)
    (toPortCandidate (machine limits) weights (openCurriculum baseline) (fun _ => ()) final ports)
    (fun cohort (demand : Comparison.Demand Tag Continuation) limit _ =>
      Comparison.Admitted SkillCost.orderedCost cohort demand limit)

/-- Reordering the vertex presentation alone cannot win an open board comparison. -/
theorem open_no_strict_of_same_order (candidate baseline : MasteryDAG (Code limits))
    (sameVertices : ∀ program, program ∈ candidate.vertices ↔ program ∈ baseline.vertices)
    (sameOrder : ∀ prior program, candidate.before prior program ↔ baseline.before prior program) :
    ¬ OpenStrictlyDominates weights final ports view Continuation candidate baseline := by
  have sameOps := compile_eq_of_shared_retrieval (machine limits) weights
    (openCurriculum_inherits candidate) (openCurriculum_inherits baseline)
    sameVertices sameOrder (fun _ => ()) final ports (fun (_ : Entrant) (_ : Code limits) => False)
  rintro ⟨_, ⟨cohort, demand, limit, bound⟩, ⟨admitted, passed⟩, rejected⟩
  exact rejected ⟨admitted, sameOps ▸ passed⟩

end Comparison

/-- Every mastered program competes at the board cue, including during partial mastery. -/
theorem mem_open_rivals {dag : MasteryDAG (Code limits)} {mastered : MasteryState (Code limits)}
    (ideal : Ideal dag mastered) (program : Code limits) :
    program ∈ rivals (openCurriculum dag) () mastered ↔ mastered program := by
  simpa only [and_true] using
    mem_rivals_iff_retrievable (openCurriculum_inherits dag) ideal.1 () program

/-- A successful compiled board assessment charges its ticks and compares the
selected program with every other mastered vertex on every visit. -/
theorem open_compiled_call_time {Tag Entrant : Type}
    {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (dag : MasteryDAG (Code limits)) (weights : Weights) (final : Tag → Bool)
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    (init : Entrant → MasteryState (Code limits))
    {mastered : MasteryState (Code limits)} {tag : Tag} {method : Method (Code limits)}
    {input : Input tag} {charge : SkillCost}
    (called : (compile (toPortCandidate (machine limits) weights (openCurriculum dag)
      (fun _ => ()) final ports init)).call mastered tag method input = some charge) :
    ∃ output trace visits,
      play (machine limits) method ((ports tag).display input) = some (output, trace, visits) ∧
      charge.time = weights.tick * (trace.map Moment.ticks).sum +
        weights.rival * ((dag.vertices.filter (fun program => by classical exact decide (mastered program))).length - 1)
          * visits.length := by
  classical
  obtain ⟨_, output, trace, visits, played, _, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) weights (openCurriculum dag)
      (fun _ => ()) final ports init).mp called
  refine ⟨output, trace, visits, played, ?_⟩
  simp only [assessCost, rivalCount]
  have filterEq :
      rivals (openCurriculum dag) () mastered =
        dag.vertices.filter (fun program => decide (mastered program)) := by
    unfold rivals
    apply List.filter_congr
    intro program member
    change program ∈ dag.vertices at member
    simp [openCurriculum, member]
  rw [filterEq]

end Ink
