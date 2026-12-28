import InkControl

/-! Response identity at a fixed Ink read. The same response map is applied to
the acquired associations and to the selected response. -/

set_option autoImplicit false

namespace Ink.Overlap

variable {Role Value Response Key : Type}

/-- Relabel the response coordinate of each acquired association. -/
def mapResponses (key : Response → Key) (memory : List (Association Role Value Response)) :
    List (Association Role Value Key) :=
  memory.map fun entry => (entry.1, key entry.2)

private theorem mem_mapResponses {key : Response → Key}
    {memory : List (Association Role Value Response)} {cue : Observation Role Value} {label : Key} :
    (cue, label) ∈ mapResponses key memory ↔
      ∃ response, (cue, response) ∈ memory ∧ key response = label := by
  constructor
  · intro present
    obtain ⟨⟨facts, response⟩, acquired, equal⟩ := List.mem_map.mp present
    obtain ⟨rfl, same⟩ := Prod.mk.inj equal
    exact ⟨response, acquired, same⟩
  · rintro ⟨response, acquired, rfl⟩
    exact List.mem_map.mpr ⟨(cue, response), acquired, rfl⟩

private theorem nodup_map_of_injective {key : Response → Key} (injective : Function.Injective key)
    {responses : List Response} (distinct : responses.Nodup) : (responses.map key).Nodup := by
  induction responses with
  | nil => simp
  | cons response rest ih =>
    obtain ⟨fresh, distinctRest⟩ := List.nodup_cons.mp distinct
    apply List.nodup_cons.mpr
    refine ⟨?_, ih distinctRest⟩
    intro present
    obtain ⟨other, acquired, equal⟩ := List.mem_map.mp present
    exact fresh ((injective equal) ▸ acquired)

variable [DecidableEq Role] [DecidableEq Value] [DecidableEq Response] [DecidableEq Key]

private theorem supported_map_subset (key : Response → Key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) (threshold : Nat) :
    supportedResponses (mapResponses key memory) observed (key selected) threshold ⊆
      (supportedResponses memory observed selected threshold).map key := by
  intro label present
  obtain ⟨different, cue, acquired, enough, agrees⟩ := mem_supportedResponses.mp present
  obtain ⟨response, acquired, equal⟩ := mem_mapResponses.mp acquired
  have originalDifferent : response ≠ selected := fun same => different (equal.symm.trans (congrArg key same))
  exact List.mem_map.mpr
    ⟨response, mem_supportedResponses.mpr ⟨originalDifferent, cue, acquired, enough, agrees⟩, equal⟩

private theorem supported_map_count_le (key : Response → Key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) (threshold : Nat) :
    (supportedResponses (mapResponses key memory) observed (key selected) threshold).length ≤
      (supportedResponses memory observed selected threshold).length := by
  simpa only [List.length_map] using
    (supportedResponses_nodup (mapResponses key memory) observed (key selected) threshold).length_le_of_subset
      (supported_map_subset key memory observed selected threshold)

private theorem fact_map_subset (key : Response → Key)
    (memory : List (Association Role Value Response)) (fact : Fact Role Value) (selected : Response) :
    factResponses (mapResponses key memory) fact (key selected) ⊆
      (factResponses memory fact selected).map key := by
  intro label present
  obtain ⟨different, cue, acquired, supports⟩ := mem_factResponses.mp present
  obtain ⟨response, acquired, equal⟩ := mem_mapResponses.mp acquired
  have originalDifferent : response ≠ selected := fun same => different (equal.symm.trans (congrArg key same))
  exact List.mem_map.mpr
    ⟨response, mem_factResponses.mpr ⟨originalDifferent, cue, acquired, supports⟩, equal⟩

/-- Relabelling responses can only remove rival identities from an unchanged observation. -/
theorem profile_mapResponses_le (key : Response → Key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    (profile (mapResponses key memory) observed (key selected)).noMoreThan
      (profile memory observed selected) := by
  constructor
  · intro threshold
    cases threshold with
    | zero =>
      simpa only [Profile.supportAtLeast_zero, profile_compatibleRivals, compatibleResponses] using
        supported_map_count_le key memory observed selected 1
    | succ threshold =>
      simpa only [profile_supportAtLeast _ _ _ (Nat.succ_pos _)] using
        supported_map_count_le key memory observed selected (threshold + 1)
  · intro threshold positive
    rw [profile_atLeast _ _ _ positive, profile_atLeast _ _ _ positive]
    apply List.countP_mono_left
    intro fact _ enough
    simp only [decide_eq_true_eq] at enough ⊢
    have count := (factResponses_nodup (mapResponses key memory) fact (key selected)).length_le_of_subset
      (fact_map_subset key memory fact selected)
    rw [List.length_map] at count
    exact Nat.le_trans enough count

/-- The comparison holds for any admissible price at the same fixed read. -/
theorem price_mapResponses_le (law : Law) (key : Response → Key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    law.price (profile (mapResponses key memory) observed (key selected)) ≤
      law.price (profile memory observed selected) :=
  law.monotone (profile_mapResponses_le key memory observed selected)

/-- An injective relabelling preserves the complete anonymous profile. -/
theorem profile_mapResponses_eq (key : Response → Key) (injective : Function.Injective key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    profile (mapResponses key memory) observed (key selected) = profile memory observed selected := by
  apply profile_eq_of_thresholds
  · intro threshold _
    apply Nat.le_antisymm (supported_map_count_le key memory observed selected threshold)
    have included : (supportedResponses memory observed selected threshold).map key ⊆
        supportedResponses (mapResponses key memory) observed (key selected) threshold := by
      intro label present
      obtain ⟨response, rival, rfl⟩ := List.mem_map.mp present
      obtain ⟨different, cue, acquired, enough, agrees⟩ := mem_supportedResponses.mp rival
      exact mem_supportedResponses.mpr
        ⟨fun same => different (injective same), cue, mem_mapResponses.mpr ⟨response, acquired, rfl⟩,
          enough, agrees⟩
    simpa only [List.length_map] using
      (nodup_map_of_injective injective (supportedResponses_nodup memory observed selected threshold)).length_le_of_subset
        included
  · intro threshold positive
    rw [profile_atLeast _ _ _ positive, profile_atLeast _ _ _ positive]
    have factCount (fact : Fact Role Value) :
        (factResponses (mapResponses key memory) fact (key selected)).length =
          (factResponses memory fact selected).length := by
      apply Nat.le_antisymm
      · simpa only [List.length_map] using
          (factResponses_nodup (mapResponses key memory) fact (key selected)).length_le_of_subset
            (fact_map_subset key memory fact selected)
      · have included : (factResponses memory fact selected).map key ⊆
            factResponses (mapResponses key memory) fact (key selected) := by
          intro label present
          obtain ⟨response, rival, rfl⟩ := List.mem_map.mp present
          obtain ⟨different, cue, acquired, supports⟩ := mem_factResponses.mp rival
          exact mem_factResponses.mpr
            ⟨fun same => different (injective same), cue, mem_mapResponses.mpr ⟨response, acquired, rfl⟩, supports⟩
        simpa only [List.length_map] using
          (nodup_map_of_injective injective (factResponses_nodup memory fact selected)).length_le_of_subset included
    simp only [factCount]

/-- Injective response identity also preserves every admissible read price. -/
theorem price_mapResponses_eq (law : Law) (key : Response → Key) (injective : Function.Injective key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    law.price (profile (mapResponses key memory) observed (key selected)) =
      law.price (profile memory observed selected) :=
  congrArg law.price (profile_mapResponses_eq key injective memory observed selected)

end Ink.Overlap

namespace Ink.Control

variable {limits : Limits}

/-- Retain precisely the recollection items whose operands determine an answer. -/
def recollectionKey (recollection : Recollection limits) : Recollection limits :=
  let keep := fun item : Glyph limits × List (Glyph limits) => (answer recollection item.2).isSome
  { recollection with
    items := recollection.items.filter keep
    cued := fun item member =>
      recollection.cued item (List.mem_filter.mp member).1 }

private theorem filter_resolving_rows (recollection : Recollection limits) (values : List (Glyph limits))
    (items : List (Glyph limits × List (Glyph limits))) :
    (items.filter fun item => (answer recollection item.2).isSome).filter (fun item => values == item.2) =
      if (answer recollection values).isSome then items.filter (fun item => values == item.2) else [] := by
  induction items with
  | nil => simp
  | cons item tail ih =>
    by_cases agrees : values = item.2
    · have same := congrArg (fun tuple => (answer recollection tuple).isSome) agrees
      have tupleMatch : (values == item.2) = true := beq_iff_eq.mpr agrees
      cases resolved : (answer recollection values).isSome <;>
        simp [tupleMatch, ← same, resolved, ih]
    · cases resolved : (answer recollection values).isSome <;>
        cases otherResolved : (answer recollection item.2).isSome <;>
          simp [agrees, resolved, otherResolved, ih]

/-- Removing unresolved tuples preserves every answer, including failure. -/
theorem answer_recollectionKey (recollection : Recollection limits) (values : List (Glyph limits)) :
    answer (recollectionKey recollection) values = answer recollection values := by
  change unanimous (((recollection.items.filter fun item => (answer recollection item.2).isSome).filter
    (fun item => values == item.2)).map Prod.fst) = _
  rw [filter_resolving_rows]
  by_cases supported : (answer recollection values).isSome = true
  · rw [ite_eq_left supported]
    rfl
  · rw [ite_eq_right supported]
    cases result : answer recollection values with
    | none => rfl
    | some glyph => exact (supported (by simp [result])).elim

/-- A pricing key follows the written continuation, keeping all its control
and geometry and using resolved recollections at its lookup instructions. -/
def Term.responseKey : Term limits → Term limits
  | .stop => .stop
  | .decline => .decline
  | .move step rest => .move step rest.responseKey
  | .inferAt recollection rest => .inferAt (recollectionKey recollection) rest.responseKey
  | .occupied offset rest => .occupied offset rest.responseKey
  | .branch field cases arms => .branch field cases fun entry => (arms entry).responseKey
  | .sweep sensor body rest => .sweep sensor body.responseKey rest.responseKey
  | .call target onSuccess onDecline => .call target.responseKey onSuccess.responseKey onDecline.responseKey
  | .recall field => .recall field
termination_by structural term => term

/-- Relabel a consequence solely for comparison at a paid read. -/
def Consequence.responseKey : Consequence limits → Consequence limits
  | .enter term => .enter term.responseKey
  | .deposit target glyph rest => .deposit target glyph rest.responseKey
  | .iterate sensor body rest => .iterate sensor body.responseKey rest.responseKey
  | .reply accepted => .reply accepted
  | .stuck => .stuck

/-- Price the selected response and acquired cues using the same identity. -/
noncomputable def responseProfile (memory : Memory limits) (facts : Observation limits)
    (selected : Consequence limits) : Overlap.Profile := by
  classical
  exact Overlap.profile (Overlap.mapResponses Consequence.responseKey memory.associations) facts selected.responseKey

/-- The pricing repair weakly lowers every admissible price at a fixed raw read. -/
theorem responsePrice_le (law : Overlap.Law) (memory : Memory limits)
    (facts : Observation limits) (selected : Consequence limits) :
    letI : DecidableEq (Consequence limits) := Classical.typeDecidableEq _
    law.price (responseProfile memory facts selected) ≤ law.price (Overlap.profile memory.associations facts selected) := by
  classical
  exact Overlap.price_mapResponses_le law Consequence.responseKey memory.associations facts selected

end Ink.Control
