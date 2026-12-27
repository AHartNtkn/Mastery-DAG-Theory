import InkExecution

set_option autoImplicit false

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
      if key (continuation true) = key (continuation false) then ⟨[], []⟩ else ⟨[1], [1]⟩ := by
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
    profile memory.associations [gateFact] (continuation false) = ⟨[1], [1]⟩ := by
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
    profile (mapResponses key memory.associations) [gateFact] (key (continuation false)) = ⟨[], []⟩ := by
  simpa [same] using guard_profile key

/-- The operational read price sees no extra rival at the common guard. -/
theorem repaired_guard_profile : responseProfile memory [gateFact] (continuation false) = ⟨[], []⟩ := by
  classical
  exact identified_guard_profile Consequence.responseKey rfl

/-- Pricing an actual read uses the normalized continuation on both sides. -/
theorem repaired_guard_read :
    (readMoment memory (((sensorField (.isGlyph gate 0)).observe exampleBoard).facts)
      (continuation false) (physical (limits := limits) [] 1 0 0)).recognition = some ⟨[], []⟩ := by
  rw [observes_gate]
  exact congrArg some repaired_guard_profile

end Ink.Control.ResponseControl
