import InkInvestmentBound

/-! A lower bound on total effort from the distinct cues that a repertoire responds to. -/

set_option autoImplicit false

namespace Ink.Control

open SkillModel Study

variable {limits : Limits}

/-- A root exposes a learned cue if it stores a response for the observation. -/
def RootCue (term : Term limits) (cue : Observation limits) : Prop :=
  ∃ response, (cue, response) ∈ casesAt term

/-- A procedure exposes the learned cues of all its instructions. -/
def Exposes (term : Term limits) (cue : Observation limits) : Prop :=
  ∃ instruction ∈ instructions term, RootCue instruction cue

/-- What has to be seen for a thing to be recalled. -/
private def cueOf (pairing : Pairing limits) : Observation limits :=
  pairing.2.1.zip (pairing.2.2.2.map some)

private def caseCues : Term limits → List (Observation limits)
  | .branch _ cases _ => cases.samples.map Sample.facts
  | _ => []

/-- The cues written out as cases of a procedure's branches. -/
private def branchCues (term : Term limits) : List (Observation limits) :=
  (instructions term).flatMap caseCues

private theorem branchCues_splice (source : Code limits) {rest : Term limits} {cue : Observation limits}
    (written : cue ∈ branchCues (Term.splice source rest)) :
    cue ∈ branchCues (Term.ofCode source) ∨ cue ∈ branchCues rest := by
  unfold branchCues at *
  induction source with
  | stop => exact .inr written
  | move step tail ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.flatMap_cons, caseCues, List.nil_append] at written ih ⊢
    exact ih written
  | inferAt recollection tail ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.flatMap_cons, caseCues, List.nil_append] at written ih ⊢
    exact ih written
  | require sensor tail ih =>
    cases sensor <;>
      simp only [Term.ofCode, Term.splice, Term.require, instructions, List.flatMap_cons, caseCues, glyphCases,
        List.attach_cons, List.attach_nil, List.map_nil, List.flatMap_nil, List.nil_append,
        List.append_nil, List.mem_append] at written ih ⊢
    · exact ih written
    · exact written.elim (fun first => .inl (.inl first)) fun later => (ih later).imp_left .inr
  | sweep sensor body tail _ ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.flatMap_cons, caseCues, List.flatMap_append,
      List.nil_append, List.mem_append] at written ih ⊢
    exact written.elim (fun first => .inl (.inl first)) fun later => (ih later).imp_left .inr

/-- Every case of a branch is a step of learning it, unless the branch belongs to a mastered skill. -/
private theorem writes_cases {known : List (Term limits)} {new : List (NewStep limits)}
    {term : Term limits} (learns : Learns known new term) {cue : Observation limits} (shown : cue ∈ branchCues term) :
    (∃ branch, .case branch cue ∈ new) ∨ ∃ prior ∈ known, cue ∈ branchCues prior := by
  unfold branchCues at *
  induction learns with
  | stop | decline | «recall» => simp [instructions, caseCues] at shown
  | move _ _ ih | occupied _ _ ih | recollect _ _ _ _ _ _ ih =>
    simp only [instructions, List.flatMap_cons, caseCues, List.nil_append] at shown
    exact ih shown
  | branch _ _ cased _ ih =>
    simp only [instructions, List.flatMap_cons, caseCues, List.mem_append] at shown
    rcases shown with here | later
    · obtain ⟨seen, listed, rfl⟩ := List.mem_map.mp here
      exact .inl ⟨_, cased seen listed⟩
    · rw [List.flatMap_assoc] at later
      obtain ⟨entry, _, shown⟩ := List.mem_flatMap.mp later
      exact ih entry shown
  | sweep _ _ _ first second | call _ _ _ _ first second =>
    simp only [instructions, List.flatMap_cons, caseCues, List.flatMap_append, List.nil_append,
      List.mem_append] at shown
    exact shown.elim first second
  | reuse _ mastered _ ih =>
    exact (branchCues_splice _ shown).elim (fun held => .inr ⟨_, mastered, held⟩) ih

/-- A cue of two or more sites comes from something recalled or from a case of a branch. -/
private theorem exposed_source {term : Term limits} {cue : Observation limits} (exposed : Exposes term cue)
    (twoSites : 2 ≤ cue.length) :
    (∃ pairing, Recalls term pairing ∧ cueOf pairing = cue) ∨ cue ∈ branchCues term := by
  obtain ⟨instruction, listed, response, stored⟩ := exposed
  cases instruction with
  | inferAt recollection rest =>
    simp only [casesAt] at stored
    split at stored
    · simp at stored
    obtain ⟨item, member, same⟩ := List.mem_filterMap.mp stored
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp same
    exact .inl ⟨(recollection.target, recollection.inputs, item),
      ⟨recollection, List.mem_filterMap.mpr ⟨_, listed, rfl⟩, List.mem_map.mpr ⟨item, member, rfl⟩⟩,
      congrArg Prod.fst same⟩
  | branch field cases arms =>
    obtain ⟨entry, _, same⟩ := List.mem_map.mp stored
    exact .inr (List.mem_flatMap.mpr ⟨_, listed, List.mem_map.mpr
      ⟨entry.val, entry.property, congrArg Prod.fst same⟩⟩)
  | sweep sensor _ _ =>
    obtain ⟨value, _, same⟩ := List.mem_map.mp stored
    have facts := congrArg Prod.fst same
    change (singletonSample sensor value).facts = cue at facts
    subst facts
    cases sensor <;> exact absurd twoSites (by change ¬ 2 ≤ 1; decide)
  | occupied =>
    obtain ⟨_, _, same⟩ := List.mem_map.mp stored
    have facts := congrArg Prod.fst same
    subst facts
    exact absurd twoSites (by change ¬ 2 ≤ 1; decide)
  | _ => simp [casesAt] at stored

namespace DAG

/-- The total effort is at least one step for each distinct cue of two or more sites that the
repertoire responds to, however the skills share them. -/
theorem Prepares.total_ge_cues {organization : Organization limits} {learning : Learning}
    (prepared : Prepares organization learning)
    (cues : List (Observation limits)) (distinct : cues.Nodup)
    (twoSites : ∀ cue ∈ cues, 2 ≤ cue.length)
    (covered : ∀ cue ∈ cues, ∃ term ∈ organization.vertices, Exposes term cue) :
    cues.length ≤ learning.total := by
  refine prepared.total_ge
    (fun term cue => (∃ pairing, Recalls term pairing ∧ cueOf pairing = cue) ∨ cue ∈ branchCues term)
    ?_ cues distinct fun cue member =>
      (covered cue member).imp fun _ held => ⟨held.1, exposed_source held.2 (twoSites cue member)⟩
  rintro known term _ ⟨new, learns, rfl⟩
  refine ⟨new.map fun | .recall pairing => cueOf pairing | .case _ seen => seen | _ => [], by simp, ?_⟩
  rintro cue (⟨pairing, recalled, rfl⟩ | shown)
  · exact (learns.memorizes recalled).elim (fun fresh => .inl (List.mem_map.mpr ⟨_, fresh, rfl⟩))
      fun ⟨prior, held, before⟩ => .inr ⟨prior, held, .inl ⟨pairing, before, rfl⟩⟩
  · exact (writes_cases learns shown).imp (fun ⟨_, fresh⟩ => List.mem_map.mpr ⟨_, fresh, rfl⟩)
      fun ⟨prior, held, before⟩ => ⟨prior, held, .inr before⟩

end DAG

end Ink.Control
