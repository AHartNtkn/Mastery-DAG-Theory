import InkStandingDispatch
import InkInvestmentBound

/-! Learning the signed Grade 4 controller as one skill. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel Study

/-- The standing controller can be acquired as a single written term. -/
def organizationFor (program : Tag → Code limits) : DAG.Organization limits where
  vertices := [controller program]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ absent => absent.elim
  irrefl := fun _ absent => absent
  trans := fun _ _ _ absent _ => absent

/-- The standing term can be learned from nothing at a finite effort. -/
theorem prepares_controller (program : Tag → Code limits) :
    ∃ learning, DAG.Prepares (organizationFor program) learning := by
  let term := controller program
  let new := (things term).map NewStep.recall ++ written term
  have inside (entry : {observed // observed ∈ operationCases.samples}) :
      (things (arm program entry)).map NewStep.recall ++ written (arm program entry) ⊆ new := by
    have here : instructions (arm program entry) ⊆ instructions term := fun _ member =>
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨entry, List.mem_attach _ _, member⟩)
    refine List.append_subset.mpr ⟨fun _ member => List.mem_append_left _ ?_, fun _ member => List.mem_append_right _ ?_⟩
    · obtain ⟨pairing, held, rfl⟩ := List.mem_map.mp member
      refine List.mem_map_of_mem ?_
      obtain ⟨recollection, listed, held⟩ := List.mem_flatMap.mp held
      obtain ⟨instruction, occurs, found⟩ := List.mem_filterMap.mp listed
      exact List.mem_flatMap.mpr ⟨recollection, List.mem_filterMap.mpr ⟨instruction, here occurs, found⟩, held⟩
    · obtain ⟨instruction, occurs, own⟩ := List.mem_flatMap.mp member
      exact List.mem_flatMap.mpr ⟨instruction, here occurs, own⟩
  have arms (entry : {observed // observed ∈ operationCases.samples}) :
      Learns ((organizationFor program).ancestors term) new (arm program entry) := by
    have included := inside entry
    unfold arm at included ⊢
    split
    · next tag found =>
      simp only [found, approach, written_move, List.append_subset, List.cons_subset] at included
      exact .move included.2.1 (.move included.2.2.1 (.move included.2.2.2.1
        (Learns.splice (program tag) .stop included.2.2.2.2 fun _ listed _ held =>
          included.1 (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, listed, held⟩)))))
    · next found =>
      simp only [found, List.append_subset] at included
      exact .decline (included.2 (by simp))
  have cases : operationCases.samples ≠ [] := by decide
  have learned : LearnsAt ((organizationFor program).ancestors term) term new.length :=
    ⟨new, .branch (branch_allowed program) (fun none => (cases none).elim) (fun entry member =>
      List.mem_append_right _ (case_written member)) arms, rfl⟩
  refine ⟨_, fun _ => new.length, fun entry member => ?_, rfl⟩
  obtain rfl := List.mem_singleton.mp member
  exact learned

end Grade4.Standing
