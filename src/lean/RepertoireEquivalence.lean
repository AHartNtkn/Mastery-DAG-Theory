import Repertoire
import InkProcedure

/-! Transport repertoire comparisons along bijections preserving public procedures. -/

set_option autoImplicit false

namespace Ink.Repertoire

open SkillModel Comparison Contracts

variable {limits : Limits}

/-- A bijection of repertoire members that preserves their public procedures. -/
structure Matching (source target : Repertoire limits) where
  forward : Code limits → Code limits
  backward : Code limits → Code limits
  maps_forward : ∀ program ∈ source.vertices, forward program ∈ target.vertices
  maps_backward : ∀ program ∈ target.vertices, backward program ∈ source.vertices
  left_inverse : ∀ program ∈ source.vertices, backward (forward program) = program
  right_inverse : ∀ program ∈ target.vertices, forward (backward program) = program
  equivalent : ∀ program ∈ source.vertices, Procedure.Equivalent program (forward program)

namespace Matching

variable {source target : Repertoire limits}

private def reverse (matching : Matching source target) : Matching target source where
  forward := matching.backward
  backward := matching.forward
  maps_forward := matching.maps_backward
  maps_backward := matching.maps_forward
  left_inverse := matching.right_inverse
  right_inverse := matching.left_inverse
  equivalent program member := by
    have same := (matching.equivalent _ (matching.maps_backward _ member)).symm
    rwa [matching.right_inverse _ member] at same

private def image (matching : Matching source target) (mastered : MasteryState (Code limits)) :
    MasteryState (Code limits) :=
  fun program => ∃ original, mastered original ∧ matching.forward original = program

private theorem image_supported (matching : Matching source target)
    {mastered : MasteryState (Code limits)}
    (supported : ∀ program, mastered program → program ∈ source.vertices) :
    ∀ program, matching.image mastered program → program ∈ target.vertices := by
  rintro _ ⟨original, known, rfl⟩
  exact matching.maps_forward original (supported original known)

private theorem image_gain (matching : Matching source target)
    (mastered : MasteryState (Code limits)) (program : Code limits) :
    matching.image (gain mastered program) = gain (matching.image mastered) (matching.forward program) := by
  funext item
  apply propext
  constructor
  · rintro ⟨original, known | rfl, mapped⟩
    · exact .inl ⟨original, known, mapped⟩
    · exact .inr mapped.symm
  · rintro (⟨original, known, mapped⟩ | rfl)
    · exact ⟨original, .inl known, mapped⟩
    · exact ⟨program, .inr rfl, rfl⟩

private def method (matching : Matching source target) (chosen : Method (Code limits)) :
    Method (Code limits) :=
  chosen.map (List.map matching.forward)

private theorem licensed (matching : Matching source target)
    {mastered : MasteryState (Code limits)} {chosen : Method (Code limits)}
    (valid : Licensed source.curriculum () mastered chosen) :
    Licensed target.curriculum () (matching.image mastered) (matching.method chosen) := by
  refine ⟨⟨matching.image_supported valid.1.1, fun _ _ impossible => impossible.elim⟩, ?_, ?_⟩
  · simpa [method] using valid.2.1
  intro queue member
  obtain ⟨original, queued, rfl⟩ := List.mem_map.mp member
  obtain ⟨nonempty, available⟩ := valid.2.2 original queued
  refine ⟨by simpa using nonempty, ?_⟩
  intro program occurs
  obtain ⟨entry, tried, rfl⟩ := List.mem_map.mp occurs
  obtain ⟨known, indexed⟩ := available entry tried
  exact ⟨⟨entry, known, rfl⟩, matching.maps_forward entry indexed⟩

private theorem map_nodup (matching : Matching source target) {items : List (Code limits)}
    (unique : items.Nodup) (supported : ∀ program ∈ items, program ∈ source.vertices) :
    (items.map matching.forward).Nodup := by
  induction items with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨absent, uniqueRest⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    refine ⟨?_, ih uniqueRest (fun p member => supported p (List.mem_cons_of_mem _ member))⟩
    rintro mapped
    obtain ⟨other, member, eq⟩ := List.mem_map.mp mapped
    have same := congrArg matching.backward eq
    rw [matching.left_inverse _ (supported _ (List.mem_cons_of_mem _ member)),
      matching.left_inverse _ (supported _ List.mem_cons_self)] at same
    exact absent (same ▸ member)

private theorem rivalCount_eq (matching : Matching source target)
    {mastered : MasteryState (Code limits)}
    (supported : ∀ program, mastered program → program ∈ source.vertices) :
    rivalCount target.curriculum () (matching.image mastered) = rivalCount source.curriculum () mastered := by
  have membership (program : Code limits) :
      program ∈ (rivals source.curriculum () mastered).map matching.forward ↔
        program ∈ rivals target.curriculum () (matching.image mastered) := by
    simp only [List.mem_map, mem_rivals]
    constructor
    · rintro ⟨entry, ⟨known, indexed⟩, rfl⟩
      exact ⟨⟨entry, known, rfl⟩, matching.maps_forward entry indexed⟩
    · rintro ⟨⟨entry, known, rfl⟩, _⟩
      exact ⟨entry, ⟨known, supported entry known⟩, rfl⟩
  have nodup := matching.map_nodup
    (items := rivals source.curriculum () mastered)
    (source.nodup.sublist List.filter_sublist)
    (fun _ member => supported _ (mem_rivals.mp member).1)
  have targetNodup : (rivals target.curriculum () (matching.image mastered)).Nodup :=
    target.nodup.sublist List.filter_sublist
  simpa only [rivalCount, List.length_map] using
    ((List.perm_ext_iff_of_nodup nodup targetNodup).mpr membership).length_eq.symm

private theorem attempt_map (matching : Matching source target)
    {queue : List (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (supported : ∀ program ∈ queue, program ∈ source.vertices)
    (attempted : attempt (machine limits) queue input = some (output, trace, visits)) :
    ∃ newTrace,
      attempt (machine limits) (queue.map matching.forward) input =
        some (output, newTrace, visits.map matching.forward) ∧
      newTrace.map Procedure.physical = trace.map Procedure.physical := by
  induction queue generalizing input trace visits with
  | nil => cases attempted
  | cons program rest ih =>
    rw [attempt] at attempted
    obtain ⟨⟨⟨board, commit⟩, head⟩, fired, next⟩ := Option.bind_eq_some_iff.mp attempted
    obtain ⟨newHead, ran, sameHead⟩ :=
      (matching.equivalent program (supported program List.mem_cons_self)).eval_physical
        ((fire_iff _ (lawful limits) _ _ _ _).mp fired)
    have newFire := (fire_iff _ (lawful limits) _ _ _ _).mpr ran
    cases commit
    · simp only [Bool.false_eq_true, ↓reduceIte] at next
      obtain ⟨⟨finalBoard, tail, remaining⟩, continued, same⟩ := Option.bind_eq_some_iff.mp next
      cases same
      obtain ⟨newTail, newRest, sameTail⟩ :=
        ih (fun item occurs => supported item (List.mem_cons_of_mem _ occurs)) continued
      exact ⟨newHead ++ newTail, by simp [attempt, newFire, newRest],
        by simp only [List.map_append, sameHead, sameTail]⟩
    · simp only [↓reduceIte] at next
      cases next
      exact ⟨newHead, by simp [attempt, newFire], sameHead⟩

private theorem play_map (matching : Matching source target)
    {chosen : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (supported : ∀ queue ∈ chosen, ∀ program ∈ queue, program ∈ source.vertices)
    (played : play (machine limits) chosen input = some (output, trace, visits)) :
    ∃ newTrace,
      play (machine limits) (matching.method chosen) input =
        some (output, newTrace, visits.map matching.forward) ∧
      newTrace.map Procedure.physical = trace.map Procedure.physical := by
  induction chosen generalizing input trace visits with
  | nil =>
    cases played
    exact ⟨[], rfl, rfl⟩
  | cons queue rest ih =>
    rw [play] at played
    obtain ⟨⟨board, head, attempts⟩, attempted, next⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨lastBoard, tail, remaining⟩, continued, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    obtain ⟨newHead, newAttempt, sameHead⟩ :=
      matching.attempt_map (supported queue List.mem_cons_self) attempted
    obtain ⟨newTail, newRest, sameTail⟩ :=
      ih (fun other member => supported other (List.mem_cons_of_mem _ member)) continued
    refine ⟨newHead ++ newTail, ?_, by simp only [List.map_append, sameHead, sameTail]⟩
    simp only [method] at newRest
    simp [method, play, newAttempt, newRest]

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (weights : Weights) (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))

private theorem call_map (matching : Matching source target)
    {mastered : MasteryState (Code limits)} {tag : Tag} {chosen : Method (Code limits)}
    {input : Input tag} {charge : SkillCost}
    (called : assessment weights ports source mastered tag chosen input = some charge) :
    assessment weights ports target (matching.image mastered) tag (matching.method chosen) input =
      some charge := by
  have exactAssessment {repertoire : Repertoire limits} {state : MasteryState (Code limits)}
      {method : Method (Code limits)} :
      assessment weights ports repertoire state tag method input = some charge ↔
      Licensed repertoire.curriculum () state method ∧ ∃ output trace visits,
        play (machine limits) method ((ports tag).display input) = some (output, trace, visits) ∧
        (tasks tag).accepts input ((ports tag).readout output) ∧
        charge = assessCost (machine limits) weights repertoire.curriculum () state trace visits :=
    exact_toPortCandidate_call (machine limits) weights repertoire.curriculum (fun _ => ()) ports
      (fun (_ : Unit) _ => False)
  obtain ⟨valid, output, trace, visits, played, accepted, oldCharge⟩ := exactAssessment.mp called
  obtain ⟨newTrace, newPlay, physical⟩ :=
    matching.play_map (fun queue queued p tried => ((valid.2.2 queue queued).2 p tried).2) played
  have newValid := matching.licensed valid
  refine exactAssessment.mpr ⟨newValid, output, newTrace, visits.map matching.forward,
    newPlay, accepted, oldCharge.trans ?_⟩
  have oldLive := execution_live_eq_slots weights valid played
  have newLive := execution_live_eq_slots weights newValid newPlay
  have ticks : newTrace.map Moment.ticks = trace.map Moment.ticks := by
    simpa only [List.map_map, Function.comp_def, Procedure.physical] using
      congrArg (List.map fun event : Nat × Nat × Nat => event.1) physical
  have marks : newTrace.map Moment.marks = trace.map Moment.marks := by
    simpa only [List.map_map, Function.comp_def, Procedure.physical] using
      congrArg (List.map fun event : Nat × Nat × Nat => event.2.2) physical
  have shared : newTrace.map Moment.shared = trace.map Moment.shared := by
    simpa only [List.map_map, Function.comp_def, Procedure.physical] using
      congrArg (List.map fun event : Nat × Nat × Nat => event.2.1) physical
  have peakEq : newTrace.foldr (fun m peak => max (weights.slot * m.shared) peak) 0 =
      trace.foldr (fun m peak => max (weights.slot * m.shared) peak) 0 := by
    simpa only [List.foldr_map] using
      congrArg (List.foldr (fun slots peak => max (weights.slot * slots) peak) 0) shared
  simp only [assessCost] at oldLive newLive ⊢
  rw [oldLive, newLive, ticks, marks, peakEq, List.length_map, matching.rivalCount_eq valid.1.1]

private def studyStep (matching : Matching source target) (step : StudyStep limits) : StudyStep limits :=
  { step with target := matching.forward step.target }

private theorem learn_map (matching : Matching source target)
    {mastered learned : MasteryState (Code limits)} {step : StudyStep limits} {charge : SkillCost}
    (acquired : (ops weights ports source).learn mastered step = some (learned, charge)) :
    (ops weights ports target).learn (matching.image mastered) (matching.studyStep step) =
      some (matching.image learned, charge) := by
  obtain ⟨⟨supported, member, fresh, achievable⟩, rfl, rfl⟩ :=
    (learn_eq_some_iff weights ports).mp acquired
  have available (segment : Code limits) :
      Preparation.Available mastered segment ↔ Preparation.Available (matching.image mastered) segment := by
    constructor
    · rintro ⟨p, known, same⟩
      exact ⟨matching.forward p, ⟨p, known, rfl⟩,
        (matching.equivalent p (supported p known)).symm.trans same⟩
    · rintro ⟨_, ⟨p, known, rfl⟩, same⟩
      exact ⟨p, known, (matching.equivalent p (supported p known)).trans same⟩
  have stillFresh : ¬ matching.image mastered (matching.forward step.target) := by
    rintro ⟨p, known, eq⟩
    have same := congrArg matching.backward eq
    rw [matching.left_inverse p (supported p known), matching.left_inverse step.target member] at same
    exact fresh (same ▸ known)
  exact (learn_eq_some_iff weights ports).mpr
    ⟨⟨matching.image_supported supported, matching.maps_forward _ member, stillFresh,
      (Preparation.Achievable.congr (matching.equivalent _ member) available).mp achievable⟩,
      matching.image_gain mastered step.target, rfl⟩

private theorem study_map (matching : Matching source target)
    {steps : List (StudyStep limits)} {mastered studied : MasteryState (Code limits)}
    {charge total : SkillCost}
    (study : Study SkillCost.orderedCost (ops weights ports source) steps mastered charge =
      some (studied, total)) :
    Study SkillCost.orderedCost (ops weights ports target)
      (steps.flatMap fun step => [matching.studyStep step]) (matching.image mastered) charge =
      some (matching.image studied, total) := by
  induction steps generalizing mastered charge with
  | nil => cases study; rfl
  | cons step rest ih =>
    rw [study_cons] at study
    cases learned : (ops weights ports source).learn mastered step with
    | none => simp [learned] at study
    | some result =>
      obtain ⟨next, cost⟩ := result
      rw [learned] at study
      rw [List.flatMap_cons, List.singleton_append, study_cons, matching.learn_map weights ports learned]
      exact ih study

variable {Continuation : Type}

private theorem passNode_map (matching : Matching source target)
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan : Prescription (StudyStep limits) (fun _ => Method (Code limits)) demand}
    {mastered : MasteryState (Code limits)} {charge : SkillCost} {log : List (Sigma Input)}
    (passes : PassNode SkillCost.orderedCost (ops weights ports source) demand limit plan mastered charge log) :
    PassNode SkillCost.orderedCost (ops weights ports target) demand limit
      (Prescription.map (fun step => [matching.studyStep step]) (fun _ => matching.method) demand plan)
      (matching.image mastered) charge log := by
  induction demand generalizing mastered charge log with
  | node tags live next child ih =>
    obtain ⟨studied, total, study, calls⟩ := passes
    refine ⟨matching.image studied, total, matching.study_map weights ports study, fun task offered input => ?_⟩
    obtain ⟨stepCharge, called, check, children⟩ := calls task offered input
    exact ⟨stepCharge, matching.call_map weights ports called, check,
      fun branch available => ih task offered branch available (children branch available)⟩

private theorem transport (matching : Matching source target) {demand : Demand Tag Continuation}
    {limit : Limit SkillCost Input demand} (passed : Passes weights ports source demand limit) :
    Passes weights ports target demand limit := by
  intro observation occupied
  obtain ⟨plan, plays⟩ := passed observation occupied
  refine ⟨Prescription.map (fun step => [matching.studyStep step]) (fun _ => matching.method) demand plan,
    fun entrant eq => ⟨?_, fun _ impossible => by cases impossible⟩⟩
  have empty : matching.image ((ops weights ports source).init entrant.val) =
      (ops weights ports target).init entrant.val :=
    funext fun _ => propext ⟨fun ⟨_, known, _⟩ => known, False.elim⟩
  rw [← empty]
  exact matching.passNode_map weights ports (plays entrant eq).1

/-- Matching public procedures preserves passage for every demand and charge limit. -/
theorem passes_iff (matching : Matching source target) (demand : Demand Tag Continuation)
    (limit : Limit SkillCost Input demand) :
    Passes weights ports source demand limit ↔ Passes weights ports target demand limit :=
  ⟨matching.transport weights ports, matching.reverse.transport weights ports⟩

/-- A matching precludes a separating gain in either direction. -/
theorem no_gain (matching : Matching source target) :
    ¬ HasGain weights ports Continuation target source := by
  rw [hasGain_iff_separating_limit]
  rintro ⟨demand, limit, _, passes, rejects⟩
  exact rejects ((matching.passes_iff weights ports demand limit).mpr passes)

end Matching
end Ink.Repertoire
