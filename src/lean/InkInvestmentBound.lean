import InkDAG

/-! Lower bounds on the effort of learning. Everything recalled has to be memorized for some
skill, and everything written is a step unless it belongs to a mastered skill. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits} {known : List (Term limits)} {new : List (NewStep limits)}
  {term : Term limits}

/-- Whoever learns a procedure is told how it starts. -/
theorem Learns.starts (learns : Learns known new term) (active : term ≠ .stop) :
    .next term ∈ new ∨ ∃ seen, .case term seen ∈ new := by
  cases learns with
  | stop => exact (active rfl).elim
  | @branch _ cases _ _ told cased =>
    by_cases none : cases.samples = []
    · exact .inl (told none)
    · obtain ⟨sample, member⟩ := List.exists_mem_of_ne_nil _ none
      exact .inr ⟨_, cased sample member⟩
  | decline told | move told | recollect told | occupied told | sweep told | «recall» told | call told
  | reuse told => exact .inl told

/-- Learning any skill other than `stop` takes some effort. -/
theorem LearnsAt.pos {effort : Nat} (learns : LearnsAt known term effort) (active : term ≠ .stop) :
    1 ≤ effort := by
  obtain ⟨_, learns, rfl⟩ := learns
  exact (learns.starts active).elim List.length_pos_of_mem fun ⟨_, member⟩ => List.length_pos_of_mem member

/-- Everything that a procedure recalls. -/
def Recalls (term : Term limits) (pairing : Pairing limits) : Prop :=
  ∃ recollection ∈ recollections term, pairing ∈ pairings recollection

private theorem recalls_splice (source : Code limits) {rest : Term limits} {pairing : Pairing limits}
    (recalled : Recalls (Term.splice source rest) pairing) :
    Recalls (Term.ofCode source) pairing ∨ Recalls rest pairing := by
  unfold Recalls recollections at *
  induction source with
  | stop => exact .inr recalled
  | move step tail ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.filterMap_cons] at recalled ih ⊢
    exact ih recalled
  | inferAt recollection tail ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.filterMap_cons, List.mem_cons,
      exists_eq_or_imp] at recalled ih ⊢
    exact recalled.elim (fun first => .inl (.inl first)) fun later => (ih later).imp_left .inr
  | require sensor tail ih =>
    cases sensor <;>
      simp only [Term.ofCode, Term.splice, Term.require, instructions, List.filterMap_cons, glyphCases,
        List.attach_cons, List.attach_nil, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at recalled ih ⊢ <;> exact ih recalled
  | sweep sensor body tail _ ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.filterMap_cons, List.filterMap_append,
      List.mem_append, or_and_right, exists_or] at recalled ih ⊢
    exact recalled.elim (fun first => .inl (.inl first)) fun later => (ih later).imp_left .inr

/-- Whatever a skill recalls is memorized for it, unless some mastered skill recalls it too. -/
theorem Learns.memorizes (learns : Learns known new term) {pairing : Pairing limits}
    (recalled : Recalls term pairing) : .recall pairing ∈ new ∨ ∃ prior ∈ known, Recalls prior pairing := by
  unfold Recalls recollections at *
  induction learns with
  | stop | decline | «recall» => simp [instructions] at recalled
  | move _ _ ih | occupied _ _ ih =>
    simp only [instructions, List.filterMap_cons] at recalled
    exact ih recalled
  | recollect _ sources mastered _ covered _ ih =>
    simp only [instructions, List.filterMap_cons, List.mem_cons, exists_eq_or_imp] at recalled
    refine recalled.elim (fun here => (covered _ here).imp_right fun ⟨source, used, held⟩ => ?_) ih
    obtain ⟨prior, member, occurs⟩ := (mastered source used).2
    exact ⟨prior, member, source, occurs, held⟩
  | branch _ _ _ _ ih =>
    simp only [instructions, List.filterMap_cons, List.filterMap_flatMap, List.mem_flatMap] at recalled
    obtain ⟨recollection, ⟨entry, _, occurs⟩, held⟩ := recalled
    exact ih entry ⟨recollection, occurs, held⟩
  | sweep _ _ _ first second | call _ _ _ _ first second =>
    simp only [instructions, List.filterMap_cons, List.filterMap_append, List.mem_append,
      or_and_right, exists_or] at recalled
    exact recalled.elim first second
  | reuse _ mastered _ ih =>
    exact (recalls_splice _ recalled).elim (fun held => .inr ⟨_, mastered, held⟩) ih

private def ownSteps : Term limits → List (NewStep limits)
  | .stop => []
  | .branch field cases arms =>
      if cases.samples = [] then [.next (.branch field cases arms)]
      else cases.samples.map fun seen => .case (.branch field cases arms) seen.facts
  | term => [.next term]

/-- The steps of writing a procedure out with nothing mastered, apart from the things it recalls. A
step occurs again for each way of coming back to the same situation. -/
def written (term : Term limits) : List (NewStep limits) := (instructions term).flatMap ownSteps

@[simp] theorem written_stop : written (.stop : Term limits) = [] := rfl
@[simp] theorem written_move (step : UnitStep) (rest : Term limits) :
    written (.move step rest) = .next (.move step rest) :: written rest := rfl
@[simp] theorem written_inferAt (recollection : Recollection limits) (rest : Term limits) :
    written (.inferAt recollection rest) = .next (.inferAt recollection rest) :: written rest := rfl
@[simp] theorem written_occupied (offset : Offset limits) (rest : Term limits) :
    written (.occupied offset rest) = .next (.occupied offset rest) :: written rest := rfl
@[simp] theorem written_sweep (sensor : Sensor limits) (body rest : Term limits) :
    written (.sweep sensor body rest) = .next (.sweep sensor body rest) :: (written body ++ written rest) := by
  simp [written, instructions, ownSteps]

@[simp] theorem written_decline : written (.decline : Term limits) = [.next .decline] := rfl

theorem case_written {field : Field limits} {cases : Cases field}
    {arms : {observed // observed ∈ cases.samples} → Term limits} {seen : Sample field} (member : seen ∈ cases.samples) :
    .case (.branch field cases arms) seen.facts ∈ written (.branch field cases arms) := by
  refine List.mem_flatMap.mpr ⟨_, List.mem_cons_self, ?_⟩
  simp only [ownSteps, List.ne_nil_of_mem member, ite_false]
  exact List.mem_map_of_mem member

@[simp] theorem written_glyph (offset : Offset limits) (glyph : Glyph limits) (rest : Term limits) :
    written (Term.require (.isGlyph offset glyph) rest) =
      .case (Term.require (.isGlyph offset glyph) rest) (singletonSample (.isGlyph offset glyph) (some glyph)).facts ::
        written rest := by
  simp [written, Term.require, instructions, ownSteps, glyphCases]

/-- With nothing to reuse, the first part of a procedure is learned from its written steps and the
things that it recalls. -/
theorem Learns.splice (source : Code limits) {rest : Term limits} (tail : Learns known new rest)
    (told : written (Term.splice source rest) ⊆ new)
    (memorized : ∀ recollection ∈ recollections (Term.ofCode source),
      ∀ pairing ∈ pairings recollection, .recall pairing ∈ new) :
    Learns known new (Term.splice source rest) := by
  unfold recollections at memorized
  induction source generalizing rest with
  | stop => exact tail
  | move step later ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.filterMap_cons, written_move,
      List.cons_subset] at memorized told ih ⊢
    exact .move told.1 (ih tail told.2 memorized)
  | inferAt recollection later ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.filterMap_cons, List.forall_mem_cons,
      written_inferAt, List.cons_subset] at memorized told ih ⊢
    exact .recollect told.1 [] (by simp) (by simp) (fun _ member => .inl (memorized.1 _ member))
      (ih tail told.2 memorized.2)
  | require sensor later ih =>
    cases sensor with
    | occupied =>
      simp only [Term.ofCode, Term.splice, Term.require, instructions, List.filterMap_cons, written_occupied,
        List.cons_subset] at memorized told ih ⊢
      exact .occupied told.1 (ih tail told.2 memorized)
    | isGlyph offset glyph =>
      simp only [Term.splice, written_glyph, List.cons_subset] at told
      simp only [Term.ofCode, Term.splice, Term.require, instructions, List.filterMap_cons, glyphCases,
        List.attach_cons, List.attach_nil, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at memorized
      refine .branch (.inr ⟨offset, glyph, _, rfl⟩) (fun none => by cases none) (fun entry member => ?_)
        fun _ => ih tail told.2 memorized
      obtain rfl := List.mem_singleton.mp member
      exact told.1
  | sweep sensor body later inner ih =>
    simp only [Term.ofCode, Term.splice, instructions, List.filterMap_cons, List.filterMap_append,
      List.mem_append, or_imp, forall_and, written_sweep, List.cons_subset,
      List.append_subset] at memorized told ih inner ⊢
    exact .sweep told.1 (inner .stop told.2.1 memorized.1) (ih tail told.2.2 memorized.2)

/-- The things that a procedure recalls, once for each place. -/
def things (term : Term limits) : List (Pairing limits) := (recollections term).flatMap pairings

theorem recalls_iff {pairing : Pairing limits} : Recalls term pairing ↔ pairing ∈ things term := by
  simp [Recalls, things, List.mem_flatMap]

/-- A written procedure can be learned from nothing, by its written steps and the things it recalls. -/
theorem LearnsAt.ofCode (known : List (Term limits)) (source : Code limits) (steps : List (NewStep limits))
    (told : written (Term.ofCode source) ⊆ steps) :
    LearnsAt known (Term.ofCode source) ((things (Term.ofCode source)).length + steps.length) :=
  ⟨(things (Term.ofCode source)).map .recall ++ steps,
    Learns.splice source .stop (fun _ member => List.mem_append_right _ (told member))
      (fun _ member _ held => List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_flatMap.mpr ⟨_, member, held⟩))), by simp⟩

/-- No mastered skill can stand in for more than one instruction. -/
def NoShortcut (known : List (Term limits)) : Prop :=
  ∀ (source : Code limits) (rest : Term limits), Term.ofCode source ∈ known →
    ∀ step ∈ written (Term.splice source rest), step = .next (Term.splice source rest) ∨ step ∈ written rest

theorem noShortcut_nil : NoShortcut ([] : List (Term limits)) := fun _ _ impossible => by cases impossible

/-- Without shortcuts, every written step has to be learned. -/
theorem Learns.written_subset (learns : Learns known new term) (short : NoShortcut known) :
    written term ⊆ new := by
  induction learns with
  | stop => simp
  | decline told | «recall» told =>
    simpa [written, instructions, ownSteps] using told
  | move told _ ih | occupied told _ ih | recollect told _ _ _ _ _ ih => simpa using ⟨told, ih⟩
  | sweep told _ _ first second => simpa using ⟨told, first, second⟩
  | call told _ _ _ first second =>
    simpa [written, instructions, ownSteps] using ⟨told, first, second⟩
  | @branch field cases arms _ told cased _ ih =>
    intro step member
    simp only [written, instructions, List.flatMap_cons, List.mem_append, List.mem_flatMap] at member
    rcases member with here | ⟨inner, ⟨entry, _, listed⟩, own⟩
    · simp only [ownSteps] at here
      split at here
      · next none => exact List.mem_singleton.mp here ▸ told none
      · obtain ⟨seen, listed, rfl⟩ := List.mem_map.mp here
        exact cased seen listed
    · exact ih entry (List.mem_flatMap.mpr ⟨inner, listed, own⟩)
  | reuse told mastered _ ih =>
    intro step member
    exact (short _ _ mastered step member).elim (fun same => same ▸ told) fun later => ih later

private theorem written_not_recall {step : NewStep limits} (member : step ∈ written term) (pairing : Pairing limits) :
    step ≠ .recall pairing := by
  rintro rfl
  obtain ⟨inner, _, own⟩ := List.mem_flatMap.mp member
  cases inner with
  | branch =>
    simp only [ownSteps] at own
    split at own <;> simp at own
  | _ => simp [ownSteps] at own

/-- Without shortcuts, a skill takes at least its distinct written steps and the distinct things that
no mastered skill recalls. -/
theorem LearnsAt.floor {effort : Nat} (learns : LearnsAt known term effort) (short : NoShortcut known)
    (owed : List (Pairing limits)) (distinct : owed.Nodup)
    (needed : ∀ pairing ∈ owed, Recalls term pairing ∧ ∀ prior ∈ known, ¬ Recalls prior pairing)
    (steps : List (NewStep limits)) (separateSteps : steps.Nodup) (places : steps ⊆ written term) :
    owed.length + steps.length ≤ effort := by
  obtain ⟨new, learns, rfl⟩ := learns
  have separate : (owed.map NewStep.recall ++ steps).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_iff_pairwise_ne.mpr (List.Pairwise.map _
      (fun _ _ unequal same => unequal (NewStep.recall.inj same)) (List.nodup_iff_pairwise_ne.mp distinct)), separateSteps, ?_⟩
    rintro _ first step second rfl
    obtain ⟨pairing, _, same⟩ := List.mem_map.mp first
    exact written_not_recall (places second) pairing same.symm
  refine Nat.le_trans (Nat.le_of_eq (by simp)) (separate.length_le_of_subset (List.append_subset.mpr ⟨?_, fun _ member => learns.written_subset short (places member)⟩))
  intro step member
  obtain ⟨pairing, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨recalled, absent⟩ := needed pairing listed
  exact (learns.memorizes recalled).resolve_right fun ⟨prior, held, already⟩ => absent prior held already

end Ink.Control.Study

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits} {organization : Organization limits} {learning : Learning}

/-- The total effort is at least one step for every distinct skill, except possibly one trivial
skill that stops at once. -/
theorem Prepares.total_ge_vertices (prepared : Prepares organization learning) :
    organization.vertices.length ≤ learning.total + 1 := by
  classical
  obtain ⟨effort, learned, rfl⟩ := prepared
  have paid : ∀ term ∈ organization.vertices, term ≠ .stop → 1 ≤ effort term :=
    fun term member active => (learned term member).pos active
  have distinct := organization.nodup
  have strong : organization.vertices.length ≤ (organization.vertices.map effort).sum +
      if Term.stop ∈ organization.vertices then 1 else 0 := by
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
        simp only [fresh, ite_false, List.length_cons, List.map_cons, List.sum_cons,
          List.mem_cons_self, ite_true] at rest ⊢
        omega
      · have current := paid term List.mem_cons_self trivialSkill
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons,
          Ne.symm trivialSkill, false_or] at rest ⊢
        omega
  refine Nat.le_trans strong (Nat.add_le_add_left ?_ _)
  split <;> omega

/-- When each skill pays for whatever none of its prerequisites already holds, the total effort
pays for everything the skills hold. A good order saves the second payment and never the first. -/
theorem Prepares.total_ge {Item : Type} (prepared : Prepares organization learning)
    (Holds : Term limits → Item → Prop)
    (pays : ∀ {known term effort}, LearnsAt known term effort → ∃ paid : List Item, paid.length ≤ effort ∧
      ∀ item, Holds term item → item ∈ paid ∨ ∃ prior ∈ known, Holds prior item)
    (items : List Item) (distinct : items.Nodup)
    (held : ∀ item ∈ items, ∃ term ∈ organization.vertices, Holds term item) :
    items.length ≤ learning.total := by
  classical
  obtain ⟨effort, learned, rfl⟩ := prepared
  let paid (term : Term limits) : List Item :=
    if member : term ∈ organization.vertices then (pays (learned term member)).choose else []
  have spec (term : Term limits) (member : term ∈ organization.vertices) :
      (paid term).length ≤ effort term ∧ ∀ item, Holds term item →
        item ∈ paid term ∨ ∃ prior ∈ organization.ancestors term, Holds prior item := by
    simpa only [paid, dite_eq_left member] using (pays (learned term member)).choose_spec
  have found : ∀ bound, ∀ {term item}, term ∈ organization.vertices → Holds term item →
      (organization.ancestors term).length = bound → ∃ source ∈ organization.vertices, item ∈ paid source := by
    intro bound
    induction bound using Nat.strongRecOn with
    | ind bound smaller =>
      intro term item vertex holds size
      rcases (spec term vertex).2 item holds with here | ⟨prior, known, earlier⟩
      · exact ⟨term, vertex, here⟩
      · have before := (organization.mem_ancestors prior term).mp known
        refine smaller _ ?_ (organization.ends _ _ before).1 earlier rfl
        have distinct : (prior :: organization.ancestors prior).Nodup :=
          List.nodup_cons.mpr ⟨fun same => organization.irrefl _ ((organization.mem_ancestors _ _).mp same),
            organization.nodup.filter _⟩
        have included : prior :: organization.ancestors prior ⊆ organization.ancestors term := by
          intro item member
          rcases List.mem_cons.mp member with rfl | earlier
          · exact known
          · exact (organization.mem_ancestors _ _).mpr
              (organization.trans _ _ _ ((organization.mem_ancestors _ _).mp earlier) before)
        have shorter := distinct.length_le_of_subset included
        rw [size] at shorter
        exact shorter
  have included : items ⊆ organization.vertices.flatMap paid := by
    intro item member
    obtain ⟨term, vertex, holds⟩ := held item member
    obtain ⟨source, known, there⟩ := found _ vertex holds rfl
    exact List.mem_flatMap.mpr ⟨source, known, there⟩
  refine Nat.le_trans (distinct.length_le_of_subset included) ?_
  have bounded : ∀ terms ⊆ organization.vertices, (terms.flatMap paid).length ≤ (terms.map effort).sum := by
    intro terms vertices
    induction terms with
    | nil => simp
    | cons term terms ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (spec term (vertices List.mem_cons_self)).1
        (ih fun prior member => vertices (List.mem_cons_of_mem _ member))
  exact bounded _ (List.Subset.refl _)

/-- Everything the skills recall has been memorized at least once. -/
theorem Prepares.total_ge_recalled (prepared : Prepares organization learning)
    (recalled : List (Pairing limits)) (distinct : recalled.Nodup)
    (held : ∀ pairing ∈ recalled, ∃ term ∈ organization.vertices, Recalls term pairing) :
    recalled.length ≤ learning.total :=
  prepared.total_ge Recalls (fun ⟨new, learns, total⟩ =>
    ⟨new.filterMap fun | .recall pairing => some pairing | _ => none,
      total ▸ List.length_filterMap_le _ _, fun _ recalled => (learns.memorizes recalled).imp_left
        fun fresh => List.mem_filterMap.mpr ⟨_, fresh, rfl⟩⟩) recalled distinct held

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}
  {presentation baselinePresentation : Presentation limits tasks content}

/-- A dominating organization has at most one skill per step of the baseline's total effort, plus
one trivial skill. -/
theorem Dominates.vertex_count_le {candidate baseline : Organization limits} {budget : Budget Input}
    (dominates : Dominates presentation baselinePresentation candidate baseline)
    (achieved : Achieves baselinePresentation baseline budget) :
    candidate.vertices.length ≤ budget.learning.total + 1 := by
  obtain ⟨⟨_, prepared, within⟩, _⟩ := dominates _ achieved
  exact Nat.le_trans prepared.total_ge_vertices (Nat.add_le_add_right within.1 _)

end Family

end Ink.Control.DAG
