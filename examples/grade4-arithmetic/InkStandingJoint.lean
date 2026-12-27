import InkStandingDispatch
import Joint
import InkWorkspace
import InkControlStudy

/-! Worksheet interpretation after printing a separate operation sign. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel Contracts

def worksheetCursor : Tag → Site
  | .placeValue | .fractionToDecimal => (0, 4)
  | .compareDecimal => (0, -2)
  | .addFraction | .subtractFraction | .multiplyFractionWhole => (0, InkFractionArithmetic.origin)
  | _ => (0, 0)

theorem display_cursor (tag : Tag) (input : Suite.Input tag) :
    (Joint.display tag input).pos = worksheetCursor tag := by
  cases tag <;> rfl

private theorem panel_east (input : FractionForm × FractionForm) :
    10 ≤ InkFractionArithmetic.panelX input := by
  unfold InkFractionArithmetic.panelX
  omega

theorem display_header_blank (tag : Tag) (input : Suite.Input tag) :
    (Joint.display tag input).ink (firstSite (worksheetCursor tag)) = none ∧
    (Joint.display tag input).ink (secondSite (worksheetCursor tag)) = none := by
  cases tag
  all_goals try exact ⟨rfl, rfl⟩
  case addFraction =>
    have east := panel_east input
    have left : ¬ (InkFractionArithmetic.panelX input ≤ -6) := by omega
    have right : ¬ (InkFractionArithmetic.panelX input ≤ -5) := by omega
    have roof : (35 : Int) ≠ 30 + 7 * (InkFractionCompare.bands input : Int) + 4 := by omega
    have west₁ : (-6 : Int) ≠ InkFractionArithmetic.panelX input - 3 := by omega
    have west₂ : (-5 : Int) ≠ InkFractionArithmetic.panelX input - 3 := by omega
    simp [Joint.display, worksheetCursor, InkFractionArithmetic.origin, InkMultiply.height, firstSite, secondSite, shift, InkFractionArithmetic.display,
      left, right, roof, west₁, west₂, InkTranslate.translate, InkFractionCompare.display,
      InkFractionCompare.displayCell, InkFractionArithmetic.worksheetRails]
  case subtractFraction =>
    have east := panel_east input.val
    have left : ¬ (InkFractionArithmetic.panelX input.val ≤ -6) := by omega
    have right : ¬ (InkFractionArithmetic.panelX input.val ≤ -5) := by omega
    have roof : (35 : Int) ≠ 30 + 7 * (InkFractionCompare.bands input.val : Int) + 4 := by omega
    have west₁ : (-6 : Int) ≠ InkFractionArithmetic.panelX input.val - 3 := by omega
    have west₂ : (-5 : Int) ≠ InkFractionArithmetic.panelX input.val - 3 := by omega
    simp [Joint.display, worksheetCursor, InkFractionArithmetic.origin, InkMultiply.height, firstSite, secondSite, shift, InkFractionArithmetic.subtractDisplay,
      InkFractionArithmetic.display, left, right, roof, west₁, west₂, InkTranslate.translate, InkFractionCompare.display,
      InkFractionCompare.displayCell, InkFractionArithmetic.worksheetRails]
  case multiplyFractionWhole =>
    have roof : (35 : Int) ≠ 30 + 7 * (InkMultiply.width input.2 : Int) + 4 := by omega
    simp [Joint.display, worksheetCursor, InkFractionArithmetic.origin, InkMultiply.height, firstSite, secondSite, shift, InkFractionArithmetic.wholeDisplay,
      InkTranslate.translate, InkMultiply.displayOperands, InkFractionArithmetic.worksheetRails, roof]

def worksheetCells (old : Site) (p : Site) : Prop := p ≠ firstSite old ∧ p ≠ secondSite old

instance (old : Site) : DecidablePred (worksheetCells old) := fun p =>
  inferInstanceAs (Decidable (p ≠ firstSite old ∧ p ≠ secondSite old))

/-- Interpret the returned worksheet without the operation sign. -/
def eraseHeader (old : Site) (board : Board limits) : Board limits :=
  { board with ink := fun p => if worksheetCells old p then board.ink p else none }

def display (tag : Tag) (input : Suite.Input tag) : Board limits :=
  withHeader tag (Joint.display tag input)

private theorem erase_display (tag : Tag) (input : Suite.Input tag) :
    { eraseHeader (worksheetCursor tag) (display tag input) with pos := worksheetCursor tag } =
      Joint.display tag input := by
  obtain ⟨firstBlank, secondBlank⟩ := display_header_blank tag input
  apply (Board.mk.injEq ..).mpr
  refine ⟨funext ?_, (display_cursor tag input).symm⟩
  intro p
  by_cases first : p = firstSite (worksheetCursor tag)
  · change (if worksheetCells (worksheetCursor tag) p then (display tag input).ink p else none) =
      (Joint.display tag input).ink p
    rw [ite_eq_right (fun inside => inside.1 first), first, firstBlank]
  by_cases second : p = secondSite (worksheetCursor tag)
  · change (if worksheetCells (worksheetCursor tag) p then (display tag input).ink p else none) =
      (Joint.display tag input).ink p
    rw [ite_eq_right (fun inside => inside.2 second), second, secondBlank]
  change (if worksheetCells (worksheetCursor tag) p then (display tag input).ink p else none) =
    (Joint.display tag input).ink p
  rw [ite_eq_left ⟨first, second⟩]
  simp only [display, withHeader, printedBody, display_cursor tag input, first, second, ite_false]

theorem display_injective (tag : Tag) : Function.Injective (display tag) := by
  intro a b same
  apply Joint.display_injective tag
  rw [← erase_display tag a, ← erase_display tag b, same]

noncomputable def representations (tag : Tag) :
    Representation (Suite.tasks tag) (Board limits) (Board limits) :=
  Representation.ofDisplay (Suite.tasks tag) (display tag) (fun same => display_injective tag same)
    (Joint.readout tag ∘ eraseHeader (worksheetCursor tag))

private theorem printed_overlay (tag : Tag) (old : Board limits) :
    Procedure.overlay (worksheetCells old.pos) old (printedBody tag old) = printedBody tag old := by
  apply (Board.mk.injEq ..).mpr
  refine ⟨funext ?_, rfl⟩
  intro p
  by_cases inside : worksheetCells old.pos p
  · obtain ⟨first, second⟩ := inside
    simp [Procedure.overlay, inside, printedBody, first, second]
  · change (if worksheetCells old.pos p then old.ink p else (printedBody tag old).ink p) =
      (printedBody tag old).ink p
    rw [ite_eq_right inside]

private theorem erase_overlay (tag : Tag) (old output : Board limits)
    (firstBlank : output.ink (firstSite old.pos) = none)
    (secondBlank : output.ink (secondSite old.pos) = none) :
    eraseHeader old.pos (Procedure.overlay (worksheetCells old.pos) output (printedBody tag old)) =
      output := by
  apply (Board.mk.injEq ..).mpr
  refine ⟨funext ?_, rfl⟩
  intro p
  by_cases first : p = firstSite old.pos
  · simp [eraseHeader, worksheetCells, first, firstBlank]
  by_cases second : p = secondSite old.pos
  · simp [eraseHeader, worksheetCells, second, secondBlank]
  simp [eraseHeader, Procedure.overlay, worksheetCells, first, second]

/-- Replay a confined original worksheet after charging for the operation sign. -/
theorem checked_worksheet (tag : Tag) (input : Suite.Input tag) {output : Board limits}
    {actions : List (Procedure.Action limits)}
    (ran : Procedure.Runs (Joint.program tag) (Joint.display tag input) (output, true) actions)
    (within : Procedure.confines (worksheetCells (worksheetCursor tag)) (worksheetCursor tag) actions)
    (accepts : (Suite.tasks tag).decoded.accepts input (Joint.readout tag output))
    (prices : Weights) (law : Overlap.Law) :
    Guarantees prices law (controllerMemory Joint.program) (display tag input)
      (fun submitted _ => (Suite.tasks tag).decoded.accepts input
        (Joint.readout tag (eraseHeader (worksheetCursor tag) submitted))) := by
  let old := Joint.display tag input
  have atCursor : old.pos = worksheetCursor tag := display_cursor tag input
  have safe : Procedure.confines (worksheetCells old.pos) old.pos actions := by
    rw [atCursor]
    exact within
  let region := worksheetCells old.pos
  have front := Procedure.replayConfined region (printedBody tag old) ran safe
  rw [printed_overlay tag old] at front
  obtain ⟨fuel, trace, evalWithHeader⟩ := front
  have evaluated : Ink.eval fuel (Joint.program tag) (printedBody tag old) =
      some ((Procedure.overlay region output (printedBody tag old), true), trace) := by
    rw [← Procedure.evaluate_forget, evalWithHeader]
    rfl
  obtain ⟨_, _, terminates, sound⟩ := controller_guarantees Joint.program tag old _ evaluated
    (prices := prices) (law := law)
  refine ⟨terminates, ?_⟩
  intro paid submitted result
  obtain ⟨rfl, _⟩ := sound paid submitted result
  have first : ¬ region (firstSite old.pos) := by simp [region, worksheetCells]
  have second : ¬ region (secondSite old.pos) := by simp [region, worksheetCells]
  obtain ⟨firstBlank, secondBlank⟩ := display_header_blank tag input
  have firstInput : old.ink (firstSite old.pos) = none := by simpa only [atCursor] using firstBlank
  have secondInput : old.ink (secondSite old.pos) = none := by simpa only [atCursor] using secondBlank
  have firstOutput := (Procedure.confines_frame region ran safe _ first).trans firstInput
  have secondOutput := (Procedure.confines_frame region ran safe _ second).trans secondInput
  rw [← atCursor, erase_overlay tag old output firstOutput secondOutput]
  exact accepts

/-- The original correctness proof applies to every confined run of that program. -/
theorem served_tag (tag : Tag) (prices : Weights) (law : Overlap.Law)
    (confined : ∀ input : Suite.Input tag, ∃ output actions,
      Procedure.Runs (Joint.program tag) (Joint.display tag input) (output, true) actions ∧
      Procedure.confines (worksheetCells (worksheetCursor tag)) (worksheetCursor tag) actions)
    (board : (representations tag).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations tag).concreteTask.accepts board
        ((representations tag).abstractOutput output)) := by
  let input := (representations tag).abstractInput board
  have displayed : display tag input = board.val := board.property.choose_spec
  obtain ⟨output, actions, ran, within⟩ := confined input
  obtain ⟨fuel, sourceTrace, evaluated⟩ := ran
  have source : Ink.eval fuel (Joint.program tag) (Joint.display tag input) =
      some ((output, true), sourceTrace) := by
    rw [← Procedure.evaluate_forget, evaluated]
    rfl
  obtain ⟨correctOutput, correctTrace, ⟨correctFuel, correctRun⟩, correct⟩ := Joint.program_runs tag input
  have left := Ink.eval_stable (Nat.le_max_left fuel correctFuel) source
  have right := Ink.eval_stable (Nat.le_max_right fuel correctFuel) correctRun
  rw [left] at right
  have sameOutput : output = correctOutput :=
    congrArg (fun result => result.1.1) (Option.some.inj right)
  have guaranteed := checked_worksheet tag input ⟨fuel, sourceTrace, evaluated⟩ within
    (by simpa only [sameOutput] using correct) prices law
  rwa [displayed] at guaranteed

/-- A physically evaluated signed worksheet can be checked directly using its readout. -/
theorem serves_printed (tag : Tag) (prices : Weights) (law : Overlap.Law)
    (solved : ∀ input : Suite.Input tag, ∃ output actions,
      Procedure.Runs (Joint.program tag) (printedBody tag (Joint.display tag input))
        (output, true) actions ∧
      (Suite.tasks tag).decoded.accepts input
        (Joint.readout tag (eraseHeader (worksheetCursor tag) output)))
    (board : (representations tag).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations tag).concreteTask.accepts board
        ((representations tag).abstractOutput output)) := by
  let input := (representations tag).abstractInput board
  have displayed : display tag input = board.val := board.property.choose_spec
  obtain ⟨output, actions, ⟨fuel, trace, labelled⟩, accepts⟩ := solved input
  have evaluated := Ink.Procedure.eval_iff_exists_actions.mpr ⟨actions, labelled⟩
  obtain ⟨_, _, terminates, sound⟩ :=
    controller_guarantees Joint.program tag (Joint.display tag input) output evaluated
      (prices := prices) (law := law)
  change Guarantees prices law (controllerMemory Joint.program) board.val
    (fun output _ => (Suite.tasks tag).decoded.accepts input
      (Joint.readout tag (eraseHeader (worksheetCursor tag) output)))
  rw [← displayed]
  refine ⟨terminates, ?_⟩
  intro paid submitted result
  obtain ⟨rfl, _⟩ := sound paid submitted result
  exact accepts

end Grade4.Standing
