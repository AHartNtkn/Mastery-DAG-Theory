import InkMachine

/-! Successful fills witness the rows of an Ink lookup on a specified entry scope. -/

set_option autoImplicit false

namespace Ink

variable {limits : Limits}

/-- A row is observed when a complete sample and the ink written by a successful fill
agree with its cue and result. The scope contains boards at entry to the lookup. -/
def ObservedRow (scope : Board limits → Prop) (table : Table limits) (row : Row limits) : Prop :=
  ∃ input output, scope input ∧
    table.inputs.mapM (sample input) = some row.2 ∧
    fill table input = some output ∧
    sample output table.target = some row.1

private theorem unanimous_member {Value : Type} [DecidableEq Value] {values : List Value}
    {value : Value} (agreed : unanimous values = some value) : value ∈ values := by
  cases values with
  | nil => simp [unanimous] at agreed
  | cons first rest =>
    simp only [unanimous] at agreed
    split at agreed
    · simp_all
    · contradiction

/-- Each observed row belongs to the supplied table. -/
theorem observedRow_mem {scope : Board limits → Prop} {table : Table limits} {row : Row limits}
    (observed : ObservedRow scope table row) : row ∈ table.rows := by
  obtain ⟨input, output, _, read, filled, written⟩ := observed
  simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at filled
  obtain ⟨_, _, samples, sampled, glyph, agreed, rfl⟩ := filled
  have sameSamples := Option.some.inj (sampled.symm.trans read)
  have sameGlyph : glyph = row.1 := by simpa [sample] using written
  subst samples glyph
  obtain ⟨matching, kept, result⟩ := List.mem_map.mp (unanimous_member agreed)
  obtain ⟨member, cue⟩ := List.mem_filter.mp kept
  have sameCue : row.2 = matching.2 := beq_iff_eq.mp cue
  have sameRow : matching = row := Prod.ext result sameCue.symm
  simpa only [sameRow] using member

private theorem unanimous_eq_of_mem {Value : Type} [DecidableEq Value] {values : List Value}
    {value member : Value} (agreed : unanimous values = some value) (included : member ∈ values) :
    member = value := by
  cases values with
  | nil => simp at included
  | cons first rest =>
    simp only [unanimous] at agreed
    split at agreed
    · have same := Option.some.inj agreed
      rcases List.mem_cons.mp included with rfl | later
      · exact same
      · have matched := List.all_eq_true.mp ‹rest.all (· == first) = true› member later
        exact (beq_iff_eq.mp matched).trans same
    · contradiction

/-- Conflicting rows suppress a fill whenever their shared cue is read. A row can
therefore affect failure even when no successful fill observes it. -/
theorem fill_none_of_conflicting_rows {table : Table limits} {input : Board limits}
    {first second : Row limits} (firstMem : first ∈ table.rows) (secondMem : second ∈ table.rows)
    (read : table.inputs.mapM (sample input) = some first.2) (sameCue : first.2 = second.2)
    (conflict : first.1 ≠ second.1) : fill table input = none := by
  cases filled : fill table input with
  | none => rfl
  | some output =>
    simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at filled
    obtain ⟨_, _, samples, sampled, glyph, agreed, _⟩ := filled
    have samplesEq := Option.some.inj (sampled.symm.trans read)
    subst samples
    have matched (row : Row limits) (member : row ∈ table.rows) (cue : first.2 = row.2) :
        row.1 = glyph :=
      unanimous_eq_of_mem agreed (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨member, beq_iff_eq.mpr cue⟩))
    exact False.elim (conflict ((matched first firstMem rfl).trans (matched second secondMem sameCue).symm))

/-- Full support requires a successful fill for each row. -/
def FullySupported (scope : Board limits → Prop) (table : Table limits) : Prop :=
  ∀ row ∈ table.rows, ObservedRow scope table row

/-- The observed row set is exactly the table's row set precisely under full support. -/
theorem observedRows_eq_iff_fullySupported (scope : Board limits → Prop) (table : Table limits) :
    ObservedRow scope table = (· ∈ table.rows) ↔ FullySupported scope table := by
  constructor
  · intro same row member
    rwa [same]
  · intro supported
    funext row
    exact propext ⟨observedRow_mem, supported row⟩

/-- Read the resulting target on a successful fill, retaining failure as absence. -/
def lookupEffect (table : Table limits) (input : Board limits) : Option (Option (Glyph limits)) :=
  (fill table input).map (fun output => sample output table.target)

private theorem observedRow_transfer {scope : Board limits → Prop} {first second : Table limits}
    (ports : first.inputs = second.inputs)
    (sameEffect : ∀ input, scope input → lookupEffect first input = lookupEffect second input)
    {row : Row limits} (observed : ObservedRow scope first row) : ObservedRow scope second row := by
  obtain ⟨input, output, inScope, read, filled, written⟩ := observed
  have produced : lookupEffect second input = some (some row.1) := by
    rw [← sameEffect input inScope]
    simp [lookupEffect, filled, written]
  obtain ⟨next, ran, wrote⟩ := Option.map_eq_some_iff.mp produced
  exact ⟨input, next, inScope, ports ▸ read, ran, wrote⟩

private theorem rows_nodup (table : Table limits) : table.rows.Nodup :=
  table.proper.1.imp (fun {first second} ordered (same : first = second) =>
    List.lt_asymm ordered (same ▸ ordered))

/-- Fixed ports and complete observation make effects identify the literal canonical table.
The lookup instruction and its automaticity key are therefore the same in any fixed mastery state. -/
theorem table_eq_of_lookupEffect {scope : Board limits → Prop} {first second : Table limits}
    (target : first.target = second.target) (ports : first.inputs = second.inputs)
    (firstSupported : FullySupported scope first) (secondSupported : FullySupported scope second)
    (sameEffect : ∀ input, scope input → lookupEffect first input = lookupEffect second input) :
    first = second := by
  have sameMembers (row : Row limits) : row ∈ first.rows ↔ row ∈ second.rows := by
    exact ⟨fun member => observedRow_mem (observedRow_transfer ports sameEffect (firstSupported _ member)),
      fun member => observedRow_mem
        (observedRow_transfer ports.symm (fun input inScope => (sameEffect input inScope).symm)
          (secondSupported _ member))⟩
  have permuted := (List.perm_ext_iff_of_nodup (rows_nodup first) (rows_nodup second)).mpr sameMembers
  have sameRows := List.Perm.eq_of_pairwise
    (fun _ _ _ _ forward backward => (List.lt_asymm forward backward).elim)
    first.proper.1 second.proper.1 permuted
  cases first
  cases second
  cases target
  cases ports
  cases sameRows
  rfl

end Ink
