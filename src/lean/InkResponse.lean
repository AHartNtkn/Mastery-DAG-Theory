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

private theorem compatible_map_subset (key : Response → Key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    compatibleResponses (mapResponses key memory) observed (key selected) ⊆
      (compatibleResponses memory observed selected).map key := by
  intro label present
  obtain ⟨different, cue, acquired, shared, agrees⟩ := mem_compatibleResponses.mp present
  obtain ⟨response, acquired, equal⟩ := mem_mapResponses.mp acquired
  have originalDifferent : response ≠ selected := fun same => different (equal.symm.trans (congrArg key same))
  exact List.mem_map.mpr
    ⟨response, mem_compatibleResponses.mpr ⟨originalDifferent, cue, acquired, shared, agrees⟩, equal⟩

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
  · simpa only [profile, List.length_map] using
      (compatibleResponses_nodup (mapResponses key memory) observed (key selected)).length_le_of_subset
        (compatible_map_subset key memory observed selected)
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
  have compatibleCount : (compatibleResponses (mapResponses key memory) observed (key selected)).length =
      (compatibleResponses memory observed selected).length := by
    apply Nat.le_antisymm
    · exact (profile_mapResponses_le key memory observed selected).1
    · have included : (compatibleResponses memory observed selected).map key ⊆
          compatibleResponses (mapResponses key memory) observed (key selected) := by
        intro label present
        obtain ⟨response, rival, rfl⟩ := List.mem_map.mp present
        obtain ⟨different, cue, acquired, shared, agrees⟩ := mem_compatibleResponses.mp rival
        exact mem_compatibleResponses.mpr
          ⟨fun same => different (injective same), cue, mem_mapResponses.mpr ⟨response, acquired, rfl⟩,
            shared, agrees⟩
      simpa only [List.length_map] using
        (nodup_map_of_injective injective (compatibleResponses_nodup memory observed selected)).length_le_of_subset
          included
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
  unfold profile
  rw [compatibleCount, List.map_congr_left (fun fact _ => factCount fact)]

/-- Injective response identity also preserves every admissible read price. -/
theorem price_mapResponses_eq (law : Law) (key : Response → Key) (injective : Function.Injective key)
    (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    law.price (profile (mapResponses key memory) observed (key selected)) =
      law.price (profile memory observed selected) :=
  congrArg law.price (profile_mapResponses_eq key injective memory observed selected)

end Ink.Overlap

namespace Ink.Control.ResponseControl

open Ink.Overlap

/-- Three glyphs, one input column, and three rows suffice for the control. -/
abbrev limits : Limits := ⟨3, 1, 2, 3⟩

def target : Offset limits := ⟨(0, 0), by decide⟩
def operand : Offset limits := ⟨(1, 0), by decide⟩
def gate : Offset limits := ⟨(0, 1), by decide⟩

private def rows (variant : Bool) : List (Glyph limits × List (Glyph limits)) :=
  [(0, [0]), (0, [1]), (if variant then 2 else 1, [1])]

/-- Input zero yields zero. Input one has two proposals in each version. -/
def table (variant : Bool) : Table limits where
  target := target
  inputs := [operand]
  ordered := by decide
  distinct := by decide
  small := by decide
  rows := rows variant
  bounded := by cases variant <;> decide
  proper := by
    cases variant <;> constructor
    · decide
    · intro row member
      simp [rows] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · decide
    · intro row member
      simp [rows] at member
      rcases member with rfl | rfl | rfl <;> rfl

/-- Both tables support a successful write as well as an unresolved input. -/
theorem answers :
    answer (table false) [0] = some 0 ∧ answer (table true) [0] = some 0 ∧
    answer (table false) [1] = none ∧ answer (table true) [1] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem fill_with (variant : Bool) (board : Board limits) :
    fill (table variant) board = (do
      guard (sample board target).isNone
      let glyph ← sample board operand
      let result ← answer (table variant) [glyph]
      let site := shift board.pos target.val
      return { board with ink := fun position => if position = site then some result else board.ink position }) := by
  change (do
    guard (sample board target).isNone
    let values ← [operand].mapM (sample board)
    let result ← answer (table variant) values
    let site := shift board.pos target.val
    return { board with ink := fun position => if position = site then some result else board.ink position }) = _
  cases targetValue : sample board target <;> cases operandValue : sample board operand <;>
    simp [operandValue, List.mapM_cons, guard]

/-- The two written lookups have the same effect at every board. -/
theorem fill_eq (board : Board limits) : fill (table false) board = fill (table true) board := by
  rw [fill_with, fill_with]
  have answersEq (glyph : Glyph limits) : answer (table false) [glyph] = answer (table true) [glyph] := by
    have bound := glyph.isLt
    change glyph.val < 3 at bound
    have values : glyph.val = 0 ∨ glyph.val = 1 ∨ glyph.val = 2 := by omega
    rcases values with zero | one | two
    · have equal : glyph = 0 := Fin.ext zero
      subst glyph
      rfl
    · have equal : glyph = 1 := Fin.ext one
      subst glyph
      rfl
    · have equal : glyph = 2 := Fin.ext two
      subst glyph
      rfl
  simp only [answersEq]

/-- The target is fresh, the operand is zero, and the guard cue is present. -/
def exampleBoard : Board limits :=
  ⟨fun site => if site = operand.val ∨ site = gate.val then some 0 else none, (0, 0)⟩

theorem successful_lookup : (fill (table false) exampleBoard).isSome = true := rfl

/-- The guard selects the written lookup before its operand is read. -/
def procedure (variant : Bool) : Term limits :=
  Term.require (.isGlyph gate 0) (.inferAt (table variant) .stop)

def continuation (variant : Bool) : Consequence limits :=
  enter (.inferAt (table variant) .stop)

theorem continuations_ne : continuation true ≠ continuation false := by
  intro same
  change Consequence.enter (.inferAt (table true) .stop) =
    Consequence.enter (.inferAt (table false) .stop) at same
  injection same with terms
  injection terms with tables
  have rowsEqual := congrArg Table.rows tables
  exact (by decide : (table true).rows ≠ (table false).rows) rowsEqual

def memory : Memory limits := ⟨[procedure false, procedure true], none⟩

def gateFact : Ink.Control.Fact limits := (gate, some 0)
def operandFact : Ink.Control.Fact limits := (operand, some 0)

theorem observes_gate :
    ((sensorField (.isGlyph gate 0)).observe exampleBoard).facts = [gateFact] := rfl

private theorem associations : memory.associations =
    [([gateFact], continuation false), ([operandFact], .deposit target 0 .stop),
     ([gateFact], continuation true), ([operandFact], .deposit target 0 .stop)] := rfl

private theorem facts_ne : gateFact ≠ operandFact := by decide

private theorem cue_responses {Key : Type} (key : Consequence limits → Key) (label : Key) :
    (∃ cue, (cue, label) ∈ mapResponses key memory.associations ∧ gateFact ∈ cue) ↔
      label = key (continuation false) ∨ label = key (continuation true) := by
  constructor
  · rintro ⟨cue, acquired, supports⟩
    simp only [associations, mapResponses, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at acquired
    rcases acquired with ⟨rfl, equal⟩ | ⟨rfl, _⟩ | ⟨rfl, equal⟩ | ⟨rfl, _⟩
    · exact Or.inl equal
    · exact False.elim (facts_ne (by simpa using supports))
    · exact Or.inr equal
    · exact False.elim (facts_ne (by simpa using supports))
  · intro support
    refine ⟨[gateFact], ?_, by simp⟩
    rcases support with rfl | rfl <;> simp [associations, mapResponses]

private theorem compatible_cue_responses {Key : Type} (key : Consequence limits → Key) (label : Key) :
    (∃ cue, (cue, label) ∈ mapResponses key memory.associations ∧
      Shares cue [gateFact] ∧ Compatible cue [gateFact]) ↔
      label = key (continuation false) ∨ label = key (continuation true) := by
  constructor
  · rintro ⟨cue, acquired, ⟨fact, inCue, observed⟩, _⟩
    obtain rfl : fact = gateFact := by simpa using observed
    exact (cue_responses key label).mp ⟨cue, acquired, inCue⟩
  · intro support
    refine ⟨[gateFact], ?_, ⟨gateFact, by simp, by simp⟩, ?_⟩
    · rcases support with rfl | rfl <;> simp [associations, mapResponses]
    · simp [Compatible]

/-- The profile on the guard counts precisely the other written continuation
if the two response keys are distinct. The later operand read cannot support
a rival because its cue concerns a different site. -/
theorem guard_profile {Key : Type} [DecidableEq Key] (key : Consequence limits → Key) :
    profile (mapResponses key memory.associations) [gateFact] (key (continuation false)) =
      if key (continuation true) = key (continuation false) then ⟨0, []⟩ else ⟨1, [1]⟩ := by
  let acquired := mapResponses key memory.associations
  let selected := key (continuation false)
  let other := key (continuation true)
  have compatibleMembers (label : Key) :
      label ∈ compatibleResponses acquired [gateFact] selected ↔ label ≠ selected ∧ label = other := by
    rw [mem_compatibleResponses, compatible_cue_responses]
    change (label ≠ selected ∧ (label = selected ∨ label = other)) ↔ _
    by_cases same : label = selected <;> simp [same]
  have factMembers (label : Key) :
      label ∈ factResponses acquired gateFact selected ↔ label ≠ selected ∧ label = other := by
    rw [mem_factResponses, cue_responses]
    change (label ≠ selected ∧ (label = selected ∨ label = other)) ↔ _
    by_cases same : label = selected <;> simp [same]
  let expected : List Key := if other = selected then [] else [other]
  have expectedMembers (label : Key) : label ∈ expected ↔ label ≠ selected ∧ label = other := by
    by_cases same : other = selected
    · simp [expected, same]
    · simp only [expected, same, ite_false, List.mem_singleton]
      exact ⟨fun equal => ⟨equal ▸ same, equal⟩, And.right⟩
  have expectedDistinct : expected.Nodup := by
    by_cases same : other = selected <;> simp [expected, same]
  have compatibleCount : (compatibleResponses acquired [gateFact] selected).length = expected.length :=
    ((List.perm_ext_iff_of_nodup (compatibleResponses_nodup acquired [gateFact] selected) expectedDistinct).mpr
      (fun label => (compatibleMembers label).trans (expectedMembers label).symm)).length_eq
  have factCount : (factResponses acquired gateFact selected).length = expected.length :=
    ((List.perm_ext_iff_of_nodup (factResponses_nodup acquired gateFact selected) expectedDistinct).mpr
      (fun label => (factMembers label).trans (expectedMembers label).symm)).length_eq
  change profile acquired [gateFact] selected = if other = selected then _ else _
  rw [profile_single_fact]
  by_cases same : other = selected <;> simp [compatibleCount, factCount, expected, same]

/-- Structural identity yields one compatible rival and one rival at the
single observed fact, although the written lookups agree on every board. -/
theorem structural_guard_profile :
    letI : DecidableEq (Consequence limits) := Classical.typeDecidableEq _
    profile memory.associations [gateFact] (continuation false) = ⟨1, [1]⟩ := by
  letI : DecidableEq (Consequence limits) := Classical.typeDecidableEq _
  have unchanged (entries : List (Association (Offset limits) (Option (Glyph limits)) (Consequence limits))) :
      mapResponses id entries = entries := by
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨cue, response⟩
      change (cue, response) :: mapResponses id rest = _
      rw [ih]
  simpa [unchanged, continuations_ne] using guard_profile (id : Consequence limits → Consequence limits)

/-- Identifying the two continuations removes the guard rivalry. -/
theorem identified_guard_profile {Key : Type} [DecidableEq Key]
    (key : Consequence limits → Key) (same : key (continuation true) = key (continuation false)) :
    profile (mapResponses key memory.associations) [gateFact] (key (continuation false)) = ⟨0, []⟩ := by
  simpa [same] using guard_profile key

end Ink.Control.ResponseControl
