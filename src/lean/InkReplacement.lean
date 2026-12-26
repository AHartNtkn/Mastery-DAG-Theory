import InkMachine

/-! Local assessment replacement for fully mastered Ink repertoires. -/

set_option autoImplicit false

namespace Ink

open SkillModel Contracts

variable {limits : Limits}

/-- Every independently retrievable program competes at the same board interface. -/
def openCurriculum (dag : MasteryDAG (Code limits)) : Curriculum (Code limits) Unit where
  toMasteryDAG := dag
  indexed := fun _ program => program ∈ dag.vertices
  indexed_mem := fun _ _ member => member

/-- The full-mastery charge for an execution segment and its number of retrievals. -/
def openCharge (weights : Weights) (dag : MasteryDAG (Code limits))
    (trace : Trace (Code limits)) (visits : Nat) : SkillCost :=
  ⟨0, 0, weights.tick * (trace.map Moment.ticks).sum +
    weights.rival * (dag.vertices.length - 1) * visits,
    trace.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0,
    (trace.map Moment.marks).sum⟩

/-- On this board, every terminating source run has a target run with the same result
and a weakly lower full-mastery charge for one visit. -/
def MatchesOn (weights : Weights) (old new : MasteryDAG (Code limits))
    (source target : Code limits) (input : Board limits) : Prop :=
  ∀ result trace, (machine limits).run source input result trace →
    ∃ newTrace, (machine limits).run target input result newTrace ∧
      SkillCost.le (openCharge weights new newTrace 1) (openCharge weights old trace 1)

/-- Each replacement preserves every terminating transition, including declines,
with a weakly lower full-mastery charge per visit. -/
structure Replacement (weights : Weights) (old new : MasteryDAG (Code limits)) where
  entry : Code limits → Code limits
  member : ∀ program ∈ old.vertices, entry program ∈ new.vertices
  run : ∀ program ∈ old.vertices, ∀ input,
    MatchesOn weights old new program (entry program) input

variable {weights : Weights} {old new : MasteryDAG (Code limits)}

private theorem openCharge_append (dag : MasteryDAG (Code limits))
    (first tail : Trace (Code limits)) (firstVisits tailVisits : Nat) :
    openCharge weights dag (first ++ tail) (firstVisits + tailVisits) =
      SkillCost.add (openCharge weights dag first firstVisits)
        (openCharge weights dag tail tailVisits) := by
  have peakAppend :
      (first ++ tail).foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0 =
        max (first.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0)
          (tail.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0) := by
    induction first with
    | nil => simp
    | cons moment rest ih => simp [ih, Nat.max_assoc]
  simp [openCharge, SkillCost.add, peakAppend, Nat.mul_add,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem openCharge_eq_assessCost (dag : MasteryDAG (Code limits))
    {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (licensed : Licensed (openCurriculum dag) () true (full dag) method)
    (played : play (machine limits) method input = some (output, trace, visits)) :
    openCharge weights dag trace visits.length =
      assessCost (machine limits) weights (openCurriculum dag) () (full dag) trace visits := by
  have slots := execution_live_eq_slots weights licensed played
  have count : rivalCount (openCurriculum dag) () (full dag) = dag.vertices.length := by
    classical
    have all : rivals (openCurriculum dag) () (full dag) = dag.vertices := by
      apply List.filter_eq_self.mpr
      intro program member
      exact decide_eq_true (And.intro member member)
    exact congrArg List.length all
  unfold assessCost at slots
  dsimp only at slots
  simp [openCharge, assessCost, count, slots]

namespace Replacement

/-- A uniform replacement exists exactly when each old program has a common match
on every board family of size at most the size of the new repertoire. The empty
board family still requires a candidate for each old program. -/
theorem nonempty_iff_bounded_boards :
    Nonempty (Replacement weights old new) ↔
      ∀ program ∈ old.vertices, ∀ k ≤ new.vertices.length, ∀ boards : Fin k → Board limits,
        ∃ candidate ∈ new.vertices, ∀ i, MatchesOn weights old new program candidate (boards i) := by
  constructor
  · rintro ⟨replacement⟩ program included k _ boards
    exact ⟨replacement.entry program, replacement.member program included,
      fun i => replacement.run program included (boards i)⟩
  · intro bounded
    classical
    have uniform (program : Code limits) (included : program ∈ old.vertices) :
        ∃ candidate ∈ new.vertices, ∀ board, MatchesOn weights old new program candidate board := by
      obtain ⟨index, passesAll⟩ := (Order.exists_uniform_iff_bounded_tests
        (fun index => MatchesOn weights old new program (new.vertices.get index))).mpr (by
          intro k withinBound boards
          obtain ⟨candidate, member, passesBoards⟩ := bounded program included k withinBound boards
          obtain ⟨index, rfl⟩ := List.mem_iff_get.mp member
          exact ⟨index, passesBoards⟩)
      exact ⟨new.vertices.get index, new.vertices.get_mem index, passesAll⟩
    let entry (program : Code limits) : Code limits :=
      if included : program ∈ old.vertices then Classical.choose (uniform program included)
      else program
    have selected (program : Code limits) (included : program ∈ old.vertices) :=
      Classical.choose_spec (uniform program included)
    exact ⟨{
      entry := entry
      member := fun program included => by simpa [entry, included] using (selected program included).1
      run := fun program included => by simpa [entry, included] using (selected program included).2
    }⟩

/-- When the repertoire does not grow, only changed entries need a local run proof. -/
def of_edits (entry : Code limits → Code limits)
    (member : ∀ program ∈ old.vertices, entry program ∈ new.vertices)
    (size : new.vertices.length ≤ old.vertices.length)
    (edited : ∀ program ∈ old.vertices, entry program ≠ program → ∀ input,
      MatchesOn weights old new program (entry program) input) :
    Replacement weights old new where
  entry := entry
  member := member
  run := by
    unfold MatchesOn
    intro program included input result trace ran
    by_cases unchanged : entry program = program
    · refine ⟨trace, unchanged.symm ▸ ran, ?_⟩
      simp only [openCharge, SkillCost.le, Nat.mul_one, Nat.le_refl, true_and, and_true]
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left weights.rival (Nat.sub_le_sub_right size 1)) _
    · exact edited program included unchanged input result trace ran

/-- Keep the original queues and priorities, replacing every program occurrence. -/
def mapMethod (replacement : Replacement weights old new) (method : Method (Code limits)) :
    Method (Code limits) :=
  method.map (List.map replacement.entry)

private theorem licensed (replacement : Replacement weights old new)
    {method : Method (Code limits)}
    (source : Licensed (openCurriculum old) () true (full old) method) :
    Licensed (openCurriculum new) () true (full new) (replacement.mapMethod method) := by
  refine ⟨full_is_ideal new, fun _ => rfl, ?_, ?_⟩
  · simpa [mapMethod] using source.2.2.1
  intro queue mapped
  obtain ⟨oldQueue, queued, rfl⟩ := List.mem_map.mp mapped
  obtain ⟨nonempty, available⟩ := source.2.2.2 oldQueue queued
  refine ⟨by simpa using nonempty, ?_⟩
  intro program occurs
  obtain ⟨oldProgram, tried, rfl⟩ := List.mem_map.mp occurs
  have member := replacement.member oldProgram (available oldProgram tried).1
  exact ⟨member, member⟩

private theorem attempt_le (replacement : Replacement weights old new)
    {queue : List (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (known : ∀ program ∈ queue, program ∈ old.vertices)
    (attempted : attempt (machine limits) queue input = some (output, trace, visits)) :
    ∃ newTrace,
      attempt (machine limits) (queue.map replacement.entry) input =
        some (output, newTrace, visits.map replacement.entry) ∧
      SkillCost.le (openCharge weights new newTrace visits.length)
        (openCharge weights old trace visits.length) := by
  induction queue generalizing input trace visits with
  | nil => cases attempted
  | cons program rest ih =>
    rw [attempt] at attempted
    obtain ⟨⟨⟨board, commit⟩, head⟩, fired, next⟩ := Option.bind_eq_some_iff.mp attempted
    obtain ⟨newHead, ran, below⟩ := replacement.run program (known program List.mem_cons_self)
      input (board, commit) head ((fire_iff _ (lawful limits) _ _ _ _).mp fired)
    have newFire := (fire_iff _ (lawful limits) _ _ _ _).mpr ran
    cases commit
    · simp only [Bool.false_eq_true, ↓reduceIte] at next
      obtain ⟨⟨finalBoard, tail, remaining⟩, continued, same⟩ := Option.bind_eq_some_iff.mp next
      cases same
      obtain ⟨newTail, newRest, tailBelow⟩ :=
        ih (fun item occurs => known item (List.mem_cons_of_mem _ occurs)) continued
      refine ⟨newHead ++ newTail, ?_, ?_⟩
      · simp [attempt, newFire, newRest]
      · simp only [List.length_cons]
        rw [Nat.add_comm remaining.length 1, openCharge_append, openCharge_append]
        exact SkillCost.orderedCost.add_le_add below tailBelow
    · simp only [↓reduceIte] at next
      cases next
      exact ⟨newHead, by simp [attempt, newFire], below⟩

/-- Transport successful plays, preserving the state after every decline and bounding total charge. -/
theorem play_le (replacement : Replacement weights old new)
    {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (source : Licensed (openCurriculum old) () true (full old) method)
    (played : play (machine limits) method input = some (output, trace, visits)) :
    Licensed (openCurriculum new) () true (full new) (replacement.mapMethod method) ∧
    ∃ newTrace,
      play (machine limits) (replacement.mapMethod method) input =
        some (output, newTrace, visits.map replacement.entry) ∧
      SkillCost.le
        (assessCost (machine limits) weights (openCurriculum new) () (full new)
          newTrace (visits.map replacement.entry))
        (assessCost (machine limits) weights (openCurriculum old) () (full old) trace visits) := by
  have transport {queues : Method (Code limits)} {start finish : Board limits}
      {intervals : Trace (Code limits)} {tried : List (Code limits)}
      (known : ∀ queue ∈ queues, ∀ program ∈ queue, program ∈ old.vertices)
      (ran : play (machine limits) queues start = some (finish, intervals, tried)) :
      ∃ newTrace, play (machine limits) (replacement.mapMethod queues) start =
        some (finish, newTrace, tried.map replacement.entry) ∧
        SkillCost.le (openCharge weights new newTrace tried.length)
          (openCharge weights old intervals tried.length) := by
    induction queues generalizing start intervals tried with
    | nil =>
      cases ran
      exact ⟨[], rfl, by simp [SkillCost.le, openCharge]⟩
    | cons queue rest ih =>
      rw [play] at ran
      obtain ⟨⟨board, head, attempts⟩, attempted, next⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨lastBoard, tail, remaining⟩, continued, same⟩ := Option.bind_eq_some_iff.mp next
      cases same
      obtain ⟨newHead, newAttempt, headBelow⟩ :=
        replacement.attempt_le (known queue List.mem_cons_self) attempted
      obtain ⟨newTail, newRest, tailBelow⟩ :=
        ih (fun other member => known other (List.mem_cons_of_mem _ member)) continued
      refine ⟨newHead ++ newTail, ?_, ?_⟩
      · simp only [mapMethod, List.map_cons, play]
        simp [newAttempt, mapMethod] at newRest ⊢
        simp [newRest]
      · simpa only [List.length_append, openCharge_append, SkillCost.orderedCost] using
          SkillCost.orderedCost.add_le_add headBelow tailBelow
  obtain ⟨newTrace, ran, below⟩ := transport
    (fun queue queued program tried => ((source.2.2.2 queue queued).2 program tried).1) played
  have target := replacement.licensed source
  refine ⟨target, newTrace, ran, ?_⟩
  rw [← openCharge_eq_assessCost _ target ran, ← openCharge_eq_assessCost _ source played,
    List.length_map]
  exact below

/-- One translated prescription transports successful calls at arbitrary shared ports. -/
theorem call_le (replacement : Replacement weights old new)
    {Tag : Type} {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    {tag : Tag} {method : Method (Code limits)} {input : Input tag} {charge : SkillCost}
    (called : call (toInterpreter (machine limits) weights (openCurriculum old)
      (fun _ => ()) (fun _ => true) ports) (full old) tag method input = some charge) :
    ∃ newCharge, call (toInterpreter (machine limits) weights (openCurriculum new)
      (fun _ => ()) (fun _ => true) ports) (full new) tag (replacement.mapMethod method) input =
        some newCharge ∧ SkillCost.le newCharge charge := by
  obtain ⟨source, output, ran, accepted⟩ := (exact_call _).mp called
  change Licensed (openCurriculum old) () true (full old) method at source
  change (play (machine limits) method ((ports tag).display input)).map _ = _ at ran
  obtain ⟨⟨board, trace, visits⟩, played, same⟩ := Option.map_eq_some_iff.mp ran
  cases same
  obtain ⟨target, newTrace, newPlay, below⟩ := replacement.play_le source played
  refine ⟨_, (exact_call _).mpr ⟨target, output, ?_, accepted⟩, below⟩
  change (play (machine limits) (replacement.mapMethod method) ((ports tag).display input)).map _ = _
  rw [newPlay]
  rfl

/-- A returning entry cannot map to itself if its per-visit rivalry charge grows.
This is an obstruction to that replacement map. -/
theorem entry_ne_self_of_more_rivals (replacement : Replacement weights old new)
    {program : Code limits} (member : program ∈ old.vertices)
    {input : Board limits} {result : Board limits × Bool} {trace : Trace (Code limits)}
    (ran : (machine limits).run program input result trace)
    (more : old.vertices.length - 1 < new.vertices.length - 1) :
    replacement.entry program ≠ program := by
  intro unchanged
  obtain ⟨newTrace, newRun, below⟩ := replacement.run program member input result trace ran
  rw [unchanged] at newRun
  obtain ⟨_, rfl⟩ := (lawful limits).unique _ _ _ _ _ _ newRun ran
  have time := below.2.2.1
  simp only [openCharge, Nat.mul_one] at time
  have dearer := Nat.mul_lt_mul_of_pos_left more weights.positive.2.2.2.2
  omega

end Replacement
end Ink
