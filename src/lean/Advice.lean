import Std

/-!
A fixed alphabet of advice symbols for choosing one acceptable option per request.
The observation is supplied externally. The selector and sender are arbitrary
functions. Sufficiency asserts existence of those functions and counts only the
alphabet, leaving their implementation and cost outside the model.
-/

set_option autoImplicit false

namespace Advice

variable {Request Observation Choice : Type}
  (observe : Request → Observation) (acceptable : Request → Choice → Prop)

/-- A selector and a request-level advice assignment suffice when their selected
choice is acceptable for each request. Unused table entries may be empty. -/
def Sufficient (symbols : Nat) : Prop :=
  ∃ (select : Observation → Fin symbols → Option Choice) (advice : Request → Fin symbols),
    ∀ request, ∃ choice, select (observe request) (advice request) = some choice ∧
      acceptable request choice

/-- At each observation a family of at most the given size hits every request's
set of acceptable choices. Repetitions in a witness family have no effect. -/
def HasHittingSets (symbols : Nat) : Prop :=
  ∀ observation, ∃ size ≤ symbols, ∃ choices : Fin size → Choice,
    ∀ request, observe request = observation → ∃ index, acceptable request (choices index)

/-- Advice suffices exactly when each observation has a small hitting set. -/
theorem sufficient_iff_hittingSets {symbols : Nat} :
    Sufficient observe acceptable symbols ↔ HasHittingSets observe acceptable symbols := by
  constructor
  · rintro ⟨select, advice, sound⟩ observation
    let choices := (List.ofFn (select observation)).filterMap id
    refine ⟨choices.length, ?_, choices.get, ?_⟩
    · simpa [choices] using List.length_filterMap_le id (List.ofFn (select observation))
    · intro request observed
      obtain ⟨choice, selected, accepted⟩ := sound request
      rw [observed] at selected
      have member : choice ∈ choices :=
        List.mem_filterMap.mpr ⟨some choice, List.mem_ofFn.mpr ⟨advice request, selected⟩, rfl⟩
      obtain ⟨index, inBounds, entry⟩ := List.mem_iff_getElem.mp member
      exact ⟨⟨index, inBounds⟩, by simpa [List.get_eq_getElem, entry] using accepted⟩
  · intro hits
    classical
    let size (observation : Observation) := (hits observation).choose
    have bounded (observation : Observation) : size observation ≤ symbols :=
      (hits observation).choose_spec.1
    let choices (observation : Observation) := (hits observation).choose_spec.2.choose
    have covers (observation : Observation) :=
      (hits observation).choose_spec.2.choose_spec
    let select (observation : Observation) (index : Fin symbols) : Option Choice :=
      if valid : index.val < size observation then
        some (choices observation ⟨index.val, valid⟩)
      else none
    have served (request : Request) :
        ∃ index : Fin symbols, ∃ choice : Choice,
          select (observe request) index = some choice ∧ acceptable request choice := by
      obtain ⟨index, accepted⟩ := covers (observe request) request rfl
      exact ⟨⟨index.val, Nat.lt_of_lt_of_le index.isLt (bounded (observe request))⟩,
        choices (observe request) index, by simp [select, size, index.isLt], accepted⟩
    exact ⟨select, fun request => (served request).choose, fun request => (served request).choose_spec⟩

/-- A finer observation, more acceptable choices, and a larger alphabet
preserve sufficiency. -/
theorem sufficient_mono {RefinedObservation : Type}
    {refineObservation : Request → RefinedObservation} {moreAcceptable : Request → Choice → Prop}
    {symbols moreSymbols : Nat} (sufficient : Sufficient observe acceptable symbols)
    (forget : RefinedObservation → Observation)
    (refines : ∀ request, forget (refineObservation request) = observe request)
    (enlarges : ∀ request choice, acceptable request choice → moreAcceptable request choice)
    (more : symbols ≤ moreSymbols) :
    Sufficient refineObservation moreAcceptable moreSymbols := by
  apply (sufficient_iff_hittingSets refineObservation moreAcceptable).mpr
  intro refined
  obtain ⟨size, bounded, choices, hits⟩ :=
    (sufficient_iff_hittingSets observe acceptable).mp sufficient (forget refined)
  refine ⟨size, Nat.le_trans bounded more, choices, fun request observed => ?_⟩
  obtain ⟨index, accepted⟩ := hits request ((refines request).symm.trans (congrArg forget observed))
  exact ⟨index, enlarges request (choices index) accepted⟩

/-- A choice belongs to the menu when it is acceptable at every matching observation. -/
def Menu {I X Y : Type} (observe : I → X) (acceptable : I → Y → Prop)
    (observation : X) (choice : Y) : Prop :=
  ∀ input, observe input = observation → acceptable input choice

/-- Requests with the same observation and symbol must share an acceptable choice.
Only occupied observation-symbol classes require such a choice. -/
theorem sufficient_iff_menus {symbols : Nat} :
    Sufficient observe acceptable symbols ↔
      ∃ advice : Request → Fin symbols,
        ∀ request, ∃ choice,
          Menu (fun other => (observe other, advice other)) acceptable
            (observe request, advice request) choice := by
  constructor
  · rintro ⟨select, advice, sound⟩
    refine ⟨advice, fun request => ?_⟩
    obtain ⟨choice, selected, _⟩ := sound request
    refine ⟨choice, fun other same => ?_⟩
    obtain ⟨otherChoice, otherSelected, accepted⟩ := sound other
    change (observe other, advice other) = (observe request, advice request) at same
    rw [(Prod.mk.inj same).1, (Prod.mk.inj same).2, selected] at otherSelected
    exact Option.some.inj otherSelected ▸ accepted
  · rintro ⟨advice, menus⟩
    classical
    let select (observation : Observation) (index : Fin symbols) : Option Choice :=
      if occupied : ∃ request, (observe request, advice request) = (observation, index) then
        some (menus occupied.choose).choose
      else none
    refine ⟨select, advice, fun request => ?_⟩
    have occupied : ∃ other, (observe other, advice other) = (observe request, advice request) :=
      ⟨request, rfl⟩
    refine ⟨(menus occupied.choose).choose, by simp only [select, dite_eq_left occupied], ?_⟩
    exact (menus occupied.choose).choose_spec request occupied.choose_spec.symm

/-- A finite family of pairwise incompatible requests at one observation needs
at least as many symbols as requests. -/
theorem symbols_ge_of_incompatible {symbols size : Nat}
    (sufficient : Sufficient observe acceptable symbols)
    (requests : Fin size → Request) (observation : Observation)
    (sameObservation : ∀ index, observe (requests index) = observation)
    (incompatible : ∀ left right, left ≠ right →
      ∀ choice, acceptable (requests left) choice → ¬ acceptable (requests right) choice) :
    size ≤ symbols := by
  obtain ⟨select, advice, sound⟩ := sufficient
  let symbol (index : Fin size) := advice (requests index)
  have injective : Function.Injective symbol := by
    intro left right equalSymbol
    apply Classical.byContradiction
    intro different
    obtain ⟨choice, selected, accepted⟩ := sound (requests left)
    obtain ⟨otherChoice, otherSelected, otherAccepted⟩ := sound (requests right)
    rw [sameObservation left] at selected
    rw [sameObservation right, ← show advice (requests left) = advice (requests right) from equalSymbol,
      selected] at otherSelected
    exact incompatible left right different choice accepted (Option.some.inj otherSelected ▸ otherAccepted)
  have distinct : (List.ofFn symbol).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro left right leftBound rightBound before same
    rw [List.getElem_ofFn, List.getElem_ofFn] at same
    have equalIndex := congrArg Fin.val (injective same)
    exact (Nat.ne_of_lt before) equalIndex
  have subset : List.ofFn symbol ⊆ List.finRange symbols := fun {_} _ =>
    List.mem_finRange _
  simpa using distinct.length_le_of_subset subset

end Advice
