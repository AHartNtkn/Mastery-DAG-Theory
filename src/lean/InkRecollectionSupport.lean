import InkMachine

/-! Successful fills witness the items of an Ink lookup on a specified entry scope. -/

set_option autoImplicit false

namespace Ink

variable {limits : Limits}

/-- A item is observed when a complete sample and the ink written by a successful fill
agree with its cue and result. The scope contains boards at entry to the lookup. -/
def ObservedItem (scope : Board limits → Prop) (recollection : Recollection limits) (item : Item limits) : Prop :=
  ∃ input output, scope input ∧
    recollection.inputs.mapM (sample input) = some item.2 ∧
    fill recollection input = some output ∧
    sample output recollection.target = some item.1

private theorem unanimous_member {Value : Type} [DecidableEq Value] {values : List Value}
    {value : Value} (agreed : unanimous values = some value) : value ∈ values := by
  cases values with
  | nil => simp [unanimous] at agreed
  | cons first rest =>
    simp only [unanimous] at agreed
    split at agreed
    · simp_all
    · contradiction

/-- Each observed item belongs to the supplied recollection. -/
theorem observedItem_mem {scope : Board limits → Prop} {recollection : Recollection limits} {item : Item limits}
    (observed : ObservedItem scope recollection item) : item ∈ recollection.items := by
  obtain ⟨input, output, _, read, filled, written⟩ := observed
  simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at filled
  obtain ⟨_, _, samples, sampled, glyph, agreed, rfl⟩ := filled
  have sameSamples := Option.some.inj (sampled.symm.trans read)
  have sameGlyph : glyph = item.1 := by simpa [sample] using written
  subst samples glyph
  obtain ⟨matching, kept, result⟩ := List.mem_map.mp (unanimous_member agreed)
  obtain ⟨member, cue⟩ := List.mem_filter.mp kept
  have sameCue : item.2 = matching.2 := beq_iff_eq.mp cue
  have sameRow : matching = item := Prod.ext result sameCue.symm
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

/-- Conflicting items suppress a fill whenever their shared cue is read. A item can
therefore affect failure even when no successful fill observes it. -/
theorem fill_none_of_conflicting_items {recollection : Recollection limits} {input : Board limits}
    {first second : Item limits} (firstMem : first ∈ recollection.items) (secondMem : second ∈ recollection.items)
    (read : recollection.inputs.mapM (sample input) = some first.2) (sameCue : first.2 = second.2)
    (conflict : first.1 ≠ second.1) : fill recollection input = none := by
  cases filled : fill recollection input with
  | none => rfl
  | some output =>
    simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at filled
    obtain ⟨_, _, samples, sampled, glyph, agreed, _⟩ := filled
    have samplesEq := Option.some.inj (sampled.symm.trans read)
    subst samples
    have matched (item : Item limits) (member : item ∈ recollection.items) (cue : first.2 = item.2) :
        item.1 = glyph :=
      unanimous_eq_of_mem agreed (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨member, beq_iff_eq.mpr cue⟩))
    exact False.elim (conflict ((matched first firstMem rfl).trans (matched second secondMem sameCue).symm))

/-- Full support requires a successful fill for each item. -/
def FullySupported (scope : Board limits → Prop) (recollection : Recollection limits) : Prop :=
  ∀ item ∈ recollection.items, ObservedItem scope recollection item

/-- The observed item set is exactly the recollection's item set precisely under full support. -/
theorem observedItems_eq_iff_fullySupported (scope : Board limits → Prop) (recollection : Recollection limits) :
    ObservedItem scope recollection = (· ∈ recollection.items) ↔ FullySupported scope recollection := by
  constructor
  · intro same item member
    rwa [same]
  · intro supported
    funext item
    exact propext ⟨observedItem_mem, supported item⟩

/-- Read the resulting target on a successful fill, retaining failure as absence. -/
def lookupEffect (recollection : Recollection limits) (input : Board limits) : Option (Option (Glyph limits)) :=
  (fill recollection input).map (fun output => sample output recollection.target)

private theorem observedItem_transfer {scope : Board limits → Prop} {first second : Recollection limits}
    (ports : first.inputs = second.inputs)
    (sameEffect : ∀ input, scope input → lookupEffect first input = lookupEffect second input)
    {item : Item limits} (observed : ObservedItem scope first item) : ObservedItem scope second item := by
  obtain ⟨input, output, inScope, read, filled, written⟩ := observed
  have produced : lookupEffect second input = some (some item.1) := by
    rw [← sameEffect input inScope]
    simp [lookupEffect, filled, written]
  obtain ⟨next, ran, wrote⟩ := Option.map_eq_some_iff.mp produced
  exact ⟨input, next, inScope, ports ▸ read, ran, wrote⟩

/-- With fixed sites and complete observation, equal effects mean the same things are recalled. -/
theorem same_items_of_lookupEffect {scope : Board limits → Prop} {first second : Recollection limits}
    (ports : first.inputs = second.inputs)
    (firstSupported : FullySupported scope first) (secondSupported : FullySupported scope second)
    (sameEffect : ∀ input, scope input → lookupEffect first input = lookupEffect second input)
    (item : Item limits) : item ∈ first.items ↔ item ∈ second.items :=
  ⟨fun member => observedItem_mem (observedItem_transfer ports sameEffect (firstSupported _ member)),
    fun member => observedItem_mem
      (observedItem_transfer ports.symm (fun input inScope => (sameEffect input inScope).symm)
        (secondSupported _ member))⟩

end Ink
