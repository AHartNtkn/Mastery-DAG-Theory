import InkControlStudy

/-! A standing controller can use only the concrete display to distinguish requests. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

/-- On an occupied display, a solving controller has a submission accepted by
every request that presents that display. -/
theorem Solves.shared_display {limits : Limits} {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    {representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits)}
    {prices : Weights} {law : Overlap.Law} {memory : Memory limits}
    (solves : Solves representations prices law memory) {tag : Tag}
    (display : (representations tag).ValidDisplay) :
    ∃ trace output, Submitted memory display.val trace output ∧
      ∀ otherTag (other : (representations otherTag).ValidDisplay), other.val = display.val →
        (representations otherTag).concreteTask.accepts other
          ((representations otherTag).abstractOutput output) := by
  obtain ⟨entry, known, standing, finishes⟩ := (solves tag display).1
  obtain ⟨trace, output, runs⟩ := finishes.some_submission
  have submitted : Submitted memory display.val trace output := ⟨entry, known, standing, runs⟩
  refine ⟨trace, output, submitted, ?_⟩
  intro otherTag other same
  exact (solves otherTag other).2 trace output (same.symm ▸ submitted)

end Ink.Control.Study
