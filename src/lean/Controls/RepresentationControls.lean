import Repertoire

/-! Ink can leave a Boolean display unchanged while a complemented readout
does the task's negation. The assessment cannot claim to have performed the negation. -/

set_option autoImplicit false

namespace RepresentationControls

open Contracts Ink SkillModel

private def negation : Task Bool Bool where
  inhabited := ⟨false⟩
  accepts input output := output = !input
  total input := ⟨!input, rfl⟩

private def limits : Limits := ⟨0, 0, 0, 0⟩
private def weights : Weights := ⟨1, 1, 1, 1, 1, by decide⟩
private def stop {bounds : Limits} : Code bounds := .stop
private def repertoire {bounds : Limits} : Repertoire bounds := ⟨[stop], by simp⟩
private def known {bounds : Limits} : MasteryState (Code bounds) := (· = stop)

private def display (bit : Bool) (row : Int := 0) : Board limits :=
  ⟨fun _ => none, (if bit then 1 else 0, row)⟩

private def interface : Representation negation (Board limits) (Board limits) where
  valid board := board.pos.1 = 0 ∨ board.pos.1 = 1
  abstractInput board := decide (board.val.pos.1 = 1)
  covers input := by
    cases input
    · exact ⟨⟨display false, Or.inl rfl⟩, rfl⟩
    · exact ⟨⟨display true, Or.inr rfl⟩, rfl⟩
  abstractOutput board := if board.pos.2 = 0 then some (!decide (board.pos.1 = 1)) else none

private theorem licensed {bounds : Limits} : Licensed (repertoire (bounds := bounds)).curriculum () known [[stop]] := by
  have ideal : Ideal (repertoire (bounds := bounds)).toMasteryDAG known :=
    ⟨fun program eq => by simpa [known, repertoire, Repertoire.toMasteryDAG] using eq, fun _ _ impossible => impossible.elim⟩
  exact ⟨ideal, by simp [Available, repertoire, Repertoire.curriculum, openCurriculum, known, Repertoire.toMasteryDAG]⟩

private theorem play_stop {limits : Limits} (board : Board limits) :
    play (machine limits) [[stop]] board = some (board, [], [stop]) := by
  have fired := (fire_iff (machine limits) (lawful limits) stop board (board, true) []).mpr ⟨1, rfl⟩
  simp [play, attempt, fired]

private theorem stop_accepted {bounds : Limits} {Input Output : Type} {task : Task Input Output}
    (representation : Representation task (Board bounds) (Board bounds))
    (input : representation.ValidDisplay)
    (accepted : representation.concreteTask.accepts input (representation.abstractOutput input.val)) :
    ∃ charge, repertoire.assessment weights (fun (_ : Unit) => representation.port) known () [[stop]] input =
      some charge := by
  refine ⟨assessCost (machine bounds) weights repertoire.curriculum () known [] [stop], ?_⟩
  apply exact_call _ |>.mpr
  refine ⟨licensed, input.val, ?_, accepted⟩
  change (play (machine bounds) [[stop]] input.val).map _ = _
  rw [play_stop]
  rfl

open Classical in
/-- Decode each valid board to a chosen correct answer for its abstract input. -/
private noncomputable def answerReadout {bounds : Limits} {Input Output : Type} (task : Task Input Output)
    (inputs : DataRepresentation Input (Board bounds)) :
    Representation task (Board bounds) (Board bounds) where
  toDataRepresentation := inputs
  abstractOutput board := if valid : inputs.valid board then
    some (task.total (inputs.abstractInput ⟨board, valid⟩)).choose else none

/-- For any task and covered input representation, some readout makes a
mastered one-stop method produce an accepted submission on every valid board. -/
theorem answer_readout_allows_stop {bounds : Limits} {Input Output : Type} (task : Task Input Output)
    (inputs : DataRepresentation Input (Board bounds)) :
    ∃ representation : Representation task (Board bounds) (Board bounds),
      representation.toDataRepresentation = inputs ∧
      ∀ input : representation.ValidDisplay, ∃ charge,
        repertoire.assessment weights (fun (_ : Unit) => representation.port) known () [[stop]] input = some charge := by
  refine ⟨answerReadout task inputs, rfl, fun input => stop_accepted _ input ?_⟩
  apply ((answerReadout task inputs).accepts_readout_iff input input.val).mpr
  refine ⟨(task.total (inputs.abstractInput input)).choose, ?_,
    (task.total (inputs.abstractInput input)).choose_spec⟩
  unfold answerReadout
  exact dite_eq_left input.property

/-- The same successful Ink execution gets no assessment charge when the
unchanged submission is on an invalid output row. -/
theorem malformed_rejected (input : interface.ValidDisplay) (offOutputRow : input.val.pos.2 ≠ 0) :
    repertoire.assessment weights (fun (_ : Unit) => interface.port) known () [[stop]] input = none := by
  unfold Repertoire.assessment Contracts.call
  have run := play_stop input.val
  simp [toInterpreter, run, interface, Representation.port, Representation.concreteTask,
    Task.decoded, offOutputRow, licensed]

end RepresentationControls
