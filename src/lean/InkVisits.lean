import InkMachine
import VisitBound

/-! Ink retained along the visits of a method, including declined programs. -/

set_option autoImplicit false

namespace Ink

open SkillModel

variable {limits : Limits}

/-- Ink on the first board persists on the second board. -/
def InkPersists (first second : Board limits) : Prop :=
  ∀ site glyph, first.ink site = some glyph → second.ink site = some glyph

/-- Recover a visit's resulting board while forgetting its decision and trace. -/
private noncomputable def visitBoard (input : Board limits) (program : Code limits) :
    Option (Board limits) :=
  (fire (machine limits) program input).map fun result => result.1.1

private theorem attempt_visitBoard {queue visits : List (Code limits)}
    {input output : Board limits} {trace : Trace (Code limits)}
    (ran : attempt (machine limits) queue input = some (output, trace, visits)) :
    visits.foldlM visitBoard input = some output := by
  induction queue generalizing input output trace visits with
  | nil => cases ran
  | cons program rest ih =>
    rw [attempt] at ran
    obtain ⟨⟨⟨display, commit⟩, head⟩, fired, next⟩ := Option.bind_eq_some_iff.mp ran
    cases commit
    · obtain ⟨⟨_, _, _⟩, remaining, equal⟩ := Option.bind_eq_some_iff.mp next
      cases equal
      simpa [visitBoard, fired] using ih remaining
    · have equal : (display, head, [program]) = (output, trace, visits) := Option.some.inj next
      cases equal
      simp [visitBoard, fired]

private theorem play_visitBoard {method : Method (Code limits)} {visits : List (Code limits)}
    {input output : Board limits} {trace : Trace (Code limits)}
    (ran : play (machine limits) method input = some (output, trace, visits)) :
    visits.foldlM visitBoard input = some output := by
  induction method generalizing input output trace visits with
  | nil =>
    cases ran
    rfl
  | cons queue rest ih =>
    rw [play] at ran
    obtain ⟨⟨_, _, _⟩, attempted, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _, _⟩, remaining, equal⟩ := Option.bind_eq_some_iff.mp next
    cases equal
    simpa [attempt_visitBoard attempted] using ih remaining

private theorem visitBoard_preserves {visits : List (Code limits)} {input output : Board limits}
    (ran : visits.foldlM visitBoard input = some output) :
    ∀ site glyph, input.ink site = some glyph → output.ink site = some glyph := by
  induction visits generalizing input with
  | nil =>
    cases ran
    exact fun _ _ present => present
  | cons program rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨display, visited, remaining⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨⟨_, commit⟩, trace⟩, fired, rfl⟩ := Option.map_eq_some_iff.mp visited
    obtain ⟨fuel, evaluated⟩ := (fire_iff (machine limits) (lawful limits) _ _ (_, commit) trace).mp fired
    exact fun site glyph present =>
      ih remaining site glyph ((eval_marks (fuel := fuel) evaluated).1 site glyph present)

/-- On a common input, extending the ordered visits preserves every glyph of the shorter play. -/
theorem play_prefix_preserves_ink
    {first second : Method (Code limits)} {input firstOutput secondOutput : Board limits}
    {firstTrace secondTrace : Trace (Code limits)} {firstVisits secondVisits : List (Code limits)}
    (firstPlayed : play (machine limits) first input = some (firstOutput, firstTrace, firstVisits))
    (secondPlayed : play (machine limits) second input = some (secondOutput, secondTrace, secondVisits))
    (ordered : firstVisits.IsPrefix secondVisits) :
    InkPersists firstOutput secondOutput := by
  obtain ⟨suffix, rfl⟩ := ordered
  have replay := play_visitBoard secondPlayed
  rw [List.foldlM_append, play_visitBoard firstPlayed] at replay
  exact visitBoard_preserves replay

section Rivals

variable {Display Program Key Cue : Type} {computation : Computation Display Program Key}

private theorem attempt_visits_subset {queue visits : List Program} {input output : Display}
    {trace : Trace Key} (ran : attempt computation queue input = some (output, trace, visits)) :
    visits ⊆ queue := by
  induction queue generalizing input output trace visits with
  | nil => cases ran
  | cons program rest ih =>
    rw [attempt] at ran
    obtain ⟨⟨⟨display, commit⟩, head⟩, _, next⟩ := Option.bind_eq_some_iff.mp ran
    cases commit
    · obtain ⟨⟨_, _, _⟩, remaining, equal⟩ := Option.bind_eq_some_iff.mp next
      cases equal
      intro item member
      rcases List.mem_cons.mp member with rfl | later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih remaining later)
    · have equal : (display, head, [program]) = (output, trace, visits) := Option.some.inj next
      cases equal
      intro item member
      exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp member))

/-- Every visit of licensed play is among the programs competing at its cue. -/
theorem play_visits_subset_rivals {curriculum : Curriculum Program Cue} {cue : Cue}
    {graduate : Bool} {mastered : MasteryState Program} {method : Method Program}
    {input output : Display} {trace : Trace Key} {visits : List Program}
    (licensed : Licensed curriculum cue graduate mastered method)
    (played : play computation method input = some (output, trace, visits)) :
    visits ⊆ rivals curriculum cue mastered := by
  have available := licensed.2.2.2
  clear licensed
  induction method generalizing input output trace visits with
  | nil =>
    cases played
    simp
  | cons queue rest ih =>
    rw [play] at played
    obtain ⟨⟨_, _, _⟩, attempted, next⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨_, _, _⟩, remaining, equal⟩ := Option.bind_eq_some_iff.mp next
    cases equal
    intro item member
    rcases List.mem_append.mp member with inQueue | inRest
    · exact mem_rivals.mpr ((available queue List.mem_cons_self).2 item
        (attempt_visits_subset attempted inQueue))
    · exact ih remaining (fun other member => available other (List.mem_cons_of_mem _ member)) inRest

end Rivals

/-- With a uniform surcharge budget, one cue and mastery state can produce at most
`2 ^ bound` pairwise incomparable ink outcomes from a common input. -/
theorem incomparable_plays_le_binary_power {Call Cue : Type} (calls : List Call)
    (curriculum : Curriculum (Code limits) Cue) (cue : Cue) (mastered : MasteryState (Code limits))
    (graduate : Bool) (weights : Weights) (input : Board limits) (bound : Nat)
    (method : Call → Method (Code limits)) (output : Call → Board limits)
    (trace : Call → Trace (Code limits)) (visits : Call → List (Code limits))
    (licensed : ∀ call ∈ calls, Licensed curriculum cue graduate mastered (method call))
    (played : ∀ call ∈ calls,
      play (machine limits) (method call) input = some (output call, trace call, visits call))
    (incomparable : calls.Pairwise (fun first second =>
      ¬ InkPersists (output first) (output second) ∧ ¬ InkPersists (output second) (output first)))
    (timeBound : ∀ call ∈ calls,
      (assessCost (machine limits) weights curriculum cue mastered (trace call) (visits call)).time ≤
        weights.tick * ((trace call).map Moment.ticks).sum + weights.rival * bound) :
    calls.length ≤ 2 ^ bound := by
  by_cases empty : calls = []
  · simp [empty]
  obtain ⟨first, member⟩ := List.exists_mem_of_ne_nil calls empty
  have visitCount := visits_bound (played first member)
  have nonempty : visits first ≠ [] := by
    intro noVisits
    have hasQueue := (licensed first member).2.2.1
    exact hasQueue (List.length_eq_zero_iff.mp (by simpa [noVisits] using visitCount))
  obtain ⟨program, visited⟩ := List.exists_mem_of_ne_nil (visits first) nonempty
  have rivalNonempty : rivals curriculum cue mastered ≠ [] :=
    List.ne_nil_of_mem (play_visits_subset_rivals (licensed first member) (played first member) visited)
  rw [← List.length_map (f := visits)]
  apply VisitBound.length_le_binary_power rivalNonempty
  · rw [List.pairwise_map]
    apply incomparable.imp_of_mem
    intro first second firstMem secondMem apart
    exact ⟨fun ordered => apart.1 (play_prefix_preserves_ink
      (played first firstMem) (played second secondMem) ordered),
      fun ordered => apart.2 (play_prefix_preserves_ink
        (played second secondMem) (played first firstMem) ordered)⟩
  · intro word member
    obtain ⟨call, listed, rfl⟩ := List.mem_map.mp member
    exact play_visits_subset_rivals (licensed call listed) (played call listed)
  · intro word member
    obtain ⟨call, listed, rfl⟩ := List.mem_map.mp member
    have charged := timeBound call listed
    simp only [assessCost, rivalCount, Nat.add_le_add_iff_left, Nat.mul_assoc] at charged
    exact Nat.le_of_mul_le_mul_left charged weights.positive.2.2.2.2

open Contracts in
/-- Distinct offered tasks with incomparable acceptable ink and a shared starting board
require enough retrieval time to distinguish their successful calls. -/
theorem offered_tasks_le_binary_power {Tag Cue Entrant : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (offered : List Tag) (distinct : offered.Nodup)
    (curriculum : Curriculum (Code limits) Cue) (weights : Weights)
    (cueOf : Tag → Cue) (final : Tag → Bool)
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    (init : Entrant → MasteryState (Code limits)) (mastered : MasteryState (Code limits))
    (cue : Cue) (board : Board limits) (bound : Nat)
    (input : ∀ tag, Input tag) (method : Tag → Method (Code limits)) (charge : Tag → SkillCost)
    (sharedCue : ∀ tag ∈ offered, cueOf tag = cue)
    (sharedBoard : ∀ tag ∈ offered, (ports tag).display (input tag) = board)
    (incomparable : ∀ first ∈ offered, ∀ second ∈ offered, first ≠ second →
      ∀ firstBoard secondBoard,
        (tasks first).accepts (input first) ((ports first).readout firstBoard) →
        (tasks second).accepts (input second) ((ports second).readout secondBoard) →
        ¬ InkPersists firstBoard secondBoard ∧ ¬ InkPersists secondBoard firstBoard)
    (called : ∀ tag ∈ offered,
      (compile (toPortCandidate (machine limits) weights curriculum cueOf final ports init)).call
          mastered tag (method tag) (input tag) = some (charge tag))
    (budget : ∀ tag ∈ offered, (charge tag).time ≤ weights.rival * bound) :
    offered.length ≤ 2 ^ bound := by
  classical
  have evidence : ∀ tag, ∃ output trace visits, tag ∈ offered →
      Licensed curriculum cue false mastered (method tag) ∧
      play (machine limits) (method tag) board = some (output, trace, visits) ∧
      (tasks tag).accepts (input tag) ((ports tag).readout output) ∧
      charge tag = assessCost (machine limits) weights curriculum cue mastered trace visits := by
    intro tag
    by_cases listed : tag ∈ offered
    · obtain ⟨license, output, trace, visits, played, accepted, charged⟩ :=
        (exact_toPortCandidate_call (machine limits) weights curriculum cueOf final ports init).mp
          (called tag listed)
      rw [sharedCue tag listed] at license charged
      rw [sharedBoard tag listed] at played
      exact ⟨output, trace, visits, fun _ =>
        ⟨⟨license.1, by simp, license.2.2⟩, played, accepted, charged⟩⟩
    · exact ⟨board, [], [], fun member => (listed member).elim⟩
  let output := fun tag => (evidence tag).choose
  let trace := fun tag => (evidence tag).choose_spec.choose
  let visits := fun tag => (evidence tag).choose_spec.choose_spec.choose
  have ran tag := (evidence tag).choose_spec.choose_spec.choose_spec
  apply incomparable_plays_le_binary_power offered curriculum cue mastered false weights board bound
    method output trace visits
  · intro tag member
    exact (ran tag member).1
  · intro tag member
    exact (ran tag member).2.1
  · apply distinct.imp_of_mem
    intro first second firstMem secondMem different
    exact incomparable first firstMem second secondMem different (output first) (output second)
      (ran first firstMem).2.2.1 (ran second secondMem).2.2.1
  · intro tag member
    rw [← (ran tag member).2.2.2]
    exact Nat.le_trans (budget tag member) (Nat.le_add_left _ _)

end Ink
