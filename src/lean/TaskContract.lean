import DataRepresentation

/-! Task correctness and board representations. -/

namespace Contracts

/-- A task has inhabited inputs and accepts at least one output for each input. -/
structure Task (Input Output : Type) where
  inhabited : Nonempty Input
  accepts : Input → Output → Prop
  total : ∀ input, ∃ output, accepts input output

/-- A decoded result is accepted when it supplies an accepted semantic output. -/
def Task.decoded {Input Output : Type} (task : Task Input Output) : Task Input (Option Output) where
  inhabited := task.inhabited
  accepts input result := ∃ output, result = some output ∧ task.accepts input output
  total input := by
    obtain ⟨output, accepted⟩ := task.total input
    exact ⟨some output, output, rfl, accepted⟩

/-- A failed decode supplies no acceptable output. -/
theorem Task.decoded_rejects_none {Input Output : Type} (task : Task Input Output) (input : Input) :
    ¬ task.decoded.accepts input none := by
  rintro ⟨_, failed, _⟩
  cases failed

/-- A way of showing a task's questions and reading its answers. A task can have many. -/
structure Port {Input Output : Type} (task : Task Input Output) (Display Submission : Type) where
  display : Input → Display
  readout : Submission → Output

/-- A task interface presents represented inputs and partially decodes submissions.
Only valid inputs must be presented. A method need only produce some accepted
output for each input, so representing every semantic output is unnecessary. -/
structure Representation {Input Output : Type} (task : Task Input Output)
    (Display Submission : Type) extends DataRepresentation Input Display where
  abstractOutput : Submission → Option Output

namespace Representation

variable {Input Output Display Submission : Type} {task : Task Input Output}
  (representation : Representation task Display Submission)

/-- The inputs of a represented task are all valid displays. -/
abbrev ValidDisplay := {display // representation.valid display}

/-- Correctness on a concrete display is semantic correctness after abstraction.
A malformed submission has no abstract output and cannot be accepted. -/
def concreteTask : Task representation.ValidDisplay (Option Output) where
  inhabited := by
    obtain ⟨input⟩ := task.inhabited
    obtain ⟨display, _⟩ := representation.covers input
    exact ⟨display⟩
  accepts display := task.decoded.accepts (representation.abstractInput display)
  total display := task.decoded.total (representation.abstractInput display)

/-- The assessment interface presents the actual display and interprets the submission. -/
def port : Port representation.concreteTask Display Submission where
  display := Subtype.val
  readout := representation.abstractOutput

/-- A concrete submission is accepted exactly when it decodes to an accepted semantic output. -/
theorem accepts_readout_iff (display : representation.ValidDisplay) (submission : Submission) :
    representation.concreteTask.accepts display (representation.abstractOutput submission) ↔
      ∃ output, representation.abstractOutput submission = some output ∧
        task.accepts (representation.abstractInput display) output :=
  Iff.rfl

/-- An injective display function defines a representation with exactly its image as valid displays. -/
noncomputable def ofDisplay (task : Task Input Output) (display : Input → Display)
    (injective : ∀ {first second}, display first = display second → first = second)
    (readout : Submission → Option Output) : Representation task Display Submission where
  toDataRepresentation := DataRepresentation.ofEncoding display injective
  abstractOutput := readout

/-- Encode an input in the representation induced by an injective display. -/
def encode {display : Input → Display}
    {injective : ∀ {first second}, display first = display second → first = second}
    {readout : Submission → Option Output} (input : Input) :
    (ofDisplay task display injective readout).ValidDisplay :=
  ⟨display input, by exact ⟨input, rfl⟩⟩

/-- Decoding an encoded input recovers its semantic value. -/
theorem abstractInput_encode {display : Input → Display}
    {injective : ∀ {first second}, display first = display second → first = second}
    {readout : Submission → Option Output} (input : Input) :
    (ofDisplay task display injective readout).abstractInput (encode (task := task) input) = input :=
  injective (encode (task := task) (injective := injective) (readout := readout) input).property.choose_spec

/-- Encoding a decoded valid display recovers that display. -/
theorem encode_abstractInput {display : Input → Display}
    {injective : ∀ {first second}, display first = display second → first = second}
    {readout : Submission → Option Output} (board : (ofDisplay task display injective readout).ValidDisplay) :
    encode (task := task) ((ofDisplay task display injective readout).abstractInput board) = board :=
  Subtype.ext board.property.choose_spec

end Representation

/-- A port admits a pure solver exactly when each display has a submission accepted by its entire fibre. -/
theorem fibres {Input Output Display Submission : Type} {task : Task Input Output} (port : Port task Display Submission) :
    (∃ solver : Display → Submission, ∀ input, task.accepts input (port.readout (solver (port.display input)))) ↔
    ∀ display, ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission) := by
  constructor
  · exact fun ⟨solver, hf⟩ display => ⟨solver display, fun input witness => witness ▸ hf input⟩
  · exact fun witness => ⟨fun display => (witness display).choose, fun input => (witness (port.display input)).choose_spec input rfl⟩

/-- It suffices to check the occupied display fibres, since task inputs are inhabited. -/
theorem fibres_range_iff {Input Output Display Submission : Type} {task : Task Input Output} (port : Port task Display Submission) :
    (∀ display, ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission)) ↔
    (∀ display, (∃ input, port.display input = display) → ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission)) := by
  classical
  refine ⟨fun witness display _ => witness display, fun witness display => ?_⟩
  by_cases reached : ∃ input, port.display input = display
  · exact witness display reached
  · obtain ⟨i₀⟩ := task.inhabited
    obtain ⟨submission, _⟩ := witness (port.display i₀) ⟨i₀, rfl⟩
    exact ⟨submission, fun input eq => (reached ⟨input, eq⟩).elim⟩

end Contracts
