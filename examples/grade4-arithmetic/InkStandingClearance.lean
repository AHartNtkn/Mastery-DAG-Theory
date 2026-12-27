import Joint
import InkStandingDispatch
import InkStandingClearanceBounds

/-! Worksheet accesses separated from the printed operation field. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Procedure

/-- These are the sites whose ink is independent of the printed operation field. -/
def bodyRegion (start : Site) (p : Site) : Prop :=
  p ≠ firstSite start ∧ p ≠ secondSite start

instance (start : Site) : DecidablePred (bodyRegion start) :=
  fun p => inferInstanceAs (Decidable (p ≠ firstSite start ∧ p ≠ secondSite start))

private theorem below_header {start p : Site} (lower : p.2 ≤ start.2 + 4) :
    bodyRegion start p := by
  constructor <;> intro same <;> have height := congrArg Prod.snd same <;>
    simp only [firstSite, secondSite, shift] at height <;> omega

private theorem boundedWorksheet (tag : Tag) (input : Joint.Input tag)
    (bounds : verticalBounds (Joint.program tag) = some (0, 4)) :
    ∃ output actions, Runs (Joint.program tag) (Joint.display tag input) (output,true) actions ∧
      confines (bodyRegion (Joint.display tag input).pos) (Joint.display tag input).pos actions := by
  obtain ⟨output, trace, ⟨fuel, evaluated⟩, _⟩ := Joint.program_runs tag input
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp evaluated
  have ran : Runs (Joint.program tag) (Joint.display tag input) (output,true) actions :=
    ⟨fuel, trace, labelled⟩
  exact ⟨output, actions, ran, confines_mono (fun _ => below_header) (confines_below bounds ran)⟩

theorem addition_clearance (input : Joint.Input .add) :
    ∃ output actions, Runs (Joint.program .add) (Joint.display .add input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .add input).pos) (Joint.display .add input).pos actions :=
  boundedWorksheet .add input (by decide +kernel)

theorem subtraction_clearance (input : Joint.Input .subtract) :
    ∃ output actions, Runs (Joint.program .subtract) (Joint.display .subtract input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .subtract input).pos) (Joint.display .subtract input).pos actions :=
  boundedWorksheet .subtract input (by decide +kernel)

theorem comparison_clearance (input : Joint.Input .compare) :
    ∃ output actions, Runs (Joint.program .compare) (Joint.display .compare input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .compare input).pos) (Joint.display .compare input).pos actions :=
  boundedWorksheet .compare input (by decide +kernel)

theorem place_value_clearance (input : Joint.Input .placeValue) :
    ∃ output actions, Runs (Joint.program .placeValue) (Joint.display .placeValue input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .placeValue input).pos) (Joint.display .placeValue input).pos actions :=
  boundedWorksheet .placeValue input (by decide +kernel)

theorem fraction_to_decimal_clearance (input : Joint.Input .fractionToDecimal) :
    ∃ output actions, Runs (Joint.program .fractionToDecimal) (Joint.display .fractionToDecimal input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .fractionToDecimal input).pos) (Joint.display .fractionToDecimal input).pos actions :=
  boundedWorksheet .fractionToDecimal input (by decide +kernel)

theorem rounding_clearance (input : Joint.Input .roundToPlace) :
    ∃ output actions, Runs (Joint.program .roundToPlace) (Joint.display .roundToPlace input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .roundToPlace input).pos) (Joint.display .roundToPlace input).pos actions :=
  boundedWorksheet .roundToPlace input (by decide +kernel)

private theorem divisionWorksheet (input : DivmodInput) :
    ∃ output actions, Runs InkDivide.program (InkDivide.display input) (output,true) actions ∧
      confines (bodyRegion (InkDivide.display input).pos) (InkDivide.display input).pos actions := by
  obtain ⟨output, actions, ran, safe⟩ := InkDivide.display_confined_runs input
  refine ⟨output, actions, ran, confines_mono ?_ safe⟩
  rintro ⟨x,y⟩ ⟨_,_, east | low⟩
  all_goals
    change bodyRegion (0,0) (x,y)
    unfold bodyRegion firstSite secondSite
    simp only [shift, Int.zero_add]
    constructor <;> intro eq
  · have := congrArg Prod.fst eq
    simp at this
    omega
  · have := congrArg Prod.fst eq
    simp at this
    omega
  · have := congrArg Prod.snd eq
    simp at this
    omega
  · have := congrArg Prod.snd eq
    simp at this
    omega

theorem divmod_clearance (input : Joint.Input .divmod) :
    ∃ output actions, Runs (Joint.program .divmod) (Joint.display .divmod input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .divmod input).pos) (Joint.display .divmod input).pos actions :=
  divisionWorksheet input

theorem improper_to_mixed_clearance (input : Joint.Input .improperToMixed) :
    ∃ output actions, Runs (Joint.program .improperToMixed) (Joint.display .improperToMixed input) (output,true) actions ∧
      confines (bodyRegion (Joint.display .improperToMixed input).pos) (Joint.display .improperToMixed input).pos actions :=
  divisionWorksheet (InkDivide.asDivisionInput input)

theorem fraction_comparison_with_header (input : Joint.Input .compareFraction) :
    ∃ out actions answer,
      Runs InkFractionCompare.program (printedBody .compareFraction (Joint.display .compareFraction input))
        (out,true) actions ∧ InkFractionCompare.readout out = some answer ∧ compareFractionCorrect input answer := by
  let printed := printedBody .compareFraction (Joint.display .compareFraction input)
  have onSheet : InkFractionCompare.OnWorksheet input printed := by
    intro u v left _ _ _
    have first : (u,v) ≠ firstSite (Joint.display .compareFraction input).pos := by
      intro same
      have east := congrArg Prod.fst same
      change u = -6 at east
      omega
    have second : (u,v) ≠ secondSite (Joint.display .compareFraction input).pos := by
      intro same
      have east := congrArg Prod.fst same
      change u = -5 at east
      omega
    exact (show printed.ink (u,v) = (InkFractionCompare.display input).ink (u,v) by
      simp [printed, printedBody, first, second, Joint.display])
  obtain ⟨out, actions, answer, ran, read, correct, _⟩ :=
    InkFractionCompare.solves_with_products_on_worksheet input printed rfl onSheet
  exact ⟨out, actions, answer, ran, read, correct⟩

end Grade4.Standing
