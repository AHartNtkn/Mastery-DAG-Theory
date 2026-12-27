import InkAdditionRepresentation
import InkCodeExecution
import InkDAG

/-! Four preparations for natural-number addition on the canonical aligned decimal
worksheet. The same written sweep is the standing entry in every case. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkStandingAddition

open Ink Ink.Control SkillModel Contracts
open Grade4.InkDecimal

inductive Plan where
  | direct
  | facts
  | column
  | factsColumn

abbrev factTerm : Term limits := Term.ofCode digitFacts
abbrev columnTerm : Term limits := Term.ofCode column
abbrev sweepTerm : Term limits := Term.ofCode program

def vertices : Plan → List (Term limits)
  | .direct => [sweepTerm]
  | .facts => [factTerm, sweepTerm]
  | .column => [columnTerm, sweepTerm]
  | .factsColumn => [factTerm, columnTerm, sweepTerm]

/-- The prerequisite relation includes the strict transitive edge in the last plan. -/
inductive Before : Plan → Term limits → Term limits → Prop where
  | factsSweep : Before .facts factTerm sweepTerm
  | columnSweep : Before .column columnTerm sweepTerm
  | bothFactsColumn : Before .factsColumn factTerm columnTerm
  | bothColumnSweep : Before .factsColumn columnTerm sweepTerm
  | bothFactsSweep : Before .factsColumn factTerm sweepTerm

def organization (plan : Plan) : DAG.Organization limits where
  entry := sweepTerm
  dag :=
    { vertices := vertices plan
      nodup := by cases plan <;> simp [vertices, Term.ofCode, Term.splice, digitFacts, column, finishColumn, program]
      before := Before plan
      ends := by intro _ _ edge; cases edge <;> simp [vertices]
      irrefl := by intro term edge; cases edge
      trans := by intro _ _ _ first second; cases first <;> cases second; exact .bothFactsSweep }

private theorem entry_learned (plan : Plan) : sweepTerm ∈ (organization plan).memory.procedures := by
  cases plan <;> simp [organization, DAG.Organization.memory, vertices]

/-- A common sufficient capacity, computed from the largest written address list. -/
noncomputable def capacity : Nat :=
  max (max (organization .direct).memory.addresses.length (organization .facts).memory.addresses.length)
    (max (organization .column).memory.addresses.length (organization .factsColumn).memory.addresses.length)

private theorem fits (plan : Plan) : Ink.Control.Fits capacity (organization plan).memory := by
  classical
  let addresses := (organization plan).memory.addresses
  have room : addresses.length ≤ capacity := by
    cases plan <;> dsimp [addresses, capacity] <;> omega
  let encode (address : {value // value ∈ addresses}) : Fin capacity :=
    ⟨addresses.idxOf address.val, Nat.lt_of_lt_of_le
      (List.idxOf_lt_length_iff.mpr address.property) room⟩
  refine ⟨encode, ?_⟩
  intro a b same
  apply Subtype.ext
  have index : addresses.idxOf a.val = addresses.idxOf b.val := congrArg Fin.val same
  have foundA := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a.property)
  have foundB := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr b.property)
  simpa only [index, foundB] using foundA.symm

private theorem completed_of_eval {memory : Memory limits} {code : Code limits}
    {fuel : Nat} {input output : Board limits} {trace : SkillModel.Trace (Code limits)}
    (ran : eval fuel code input = some ((output, true), trace)) :
    Study.Completed memory (Term.ofCode code) input := by
  obtain ⟨actual, path, _⟩ := ofCode_execution ran memory []
  exact ⟨output, true, actual, path.run⟩

/-- Reuse is justified by a completed run that enters the guarded body. -/
private theorem sweep_scope (memory : Memory limits) :
    ∃ board, Study.SweepHead memory (Study.Completed memory sweepTerm)
      hasColumn columnTerm board ∧ sees board hasColumn = true := by
  obtain ⟨output, trace, ran, _⟩ := solves_addition (0, 0)
  exact ⟨display (0, 0), .entry (completed_of_eval ran), by decide⟩

private theorem column_scope (memory : Memory limits) :
    ∃ board, Study.Completed memory columnTerm board := by
  obtain ⟨output, actions, fuel, trace, ran⟩ := column_starts_digit_pair 0 0
  exact ⟨display (0, 0), completed_of_eval (Procedure.eval_iff_exists_actions.mpr ⟨actions, ran⟩)⟩

section Study

variable {earlier resulting : Memory limits} {scope : Study.Scope limits}

private theorem studyFact :
    Study.Derives weights earlier resulting .study scope factTerm 104 103 :=
  .lookup .stop

private theorem studyTail :
    Study.Derives weights earlier resulting .study scope (Term.ofCode finishColumn) 89 41 :=
  .lookup (.lookup (.lookup (.move .stop)))

private theorem studyColumn :
    Study.Derives weights earlier resulting .study scope columnTerm 193 103 :=
  .lookup studyTail

private theorem reuseFact (known : factTerm ∈ earlier.procedures)
    (invoked : ∃ board, scope board) :
    Study.Derives weights earlier resulting .study scope columnTerm 93 41 :=
  .reuse (source := digitFacts) invoked known (.lookup .stop) studyTail

private theorem reuseColumn (known : columnTerm ∈ earlier.procedures)
    (invoked : ∃ board, scope board) :
    Study.Derives weights earlier resulting .study scope columnTerm 15 3 :=
  .reuse (source := column) (rest := .stop) invoked known
    (.lookup (.lookup (.lookup (.lookup (.move .stop))))) .stop

private abbrev Earlier (plan : Plan) (term : Term limits) := (organization plan).ancestors term

private abbrev Acquires (plan : Plan) (term : Term limits) (work peak : Nat) :=
  let earlier := Earlier plan term
  let resulting := Study.install earlier term
  Study.Derives weights earlier resulting .study (Study.Completed resulting term) term work peak

private theorem directSweep : Acquires .direct sweepTerm 197 105 :=
  .sweep studyColumn .stop

private theorem factsSweep : Acquires .facts sweepTerm 97 43 :=
  .sweep (reuseFact ((organization .facts).mem_ancestors _ _ |>.mpr Before.factsSweep)
    (sweep_scope _)) .stop

private theorem columnSweep : Acquires .column sweepTerm 19 5 :=
  .sweep (reuseColumn ((organization .column).mem_ancestors _ _ |>.mpr Before.columnSweep)
    (sweep_scope _)) .stop

private theorem bothColumn : Acquires .factsColumn columnTerm 93 41 :=
  reuseFact ((organization .factsColumn).mem_ancestors _ _ |>.mpr Before.bothFactsColumn) (column_scope _)

private theorem bothSweep : Acquires .factsColumn sweepTerm 19 5 :=
  .sweep (reuseColumn ((organization .factsColumn).mem_ancestors _ _ |>.mpr Before.bothColumnSweep)
    (sweep_scope _)) .stop

end Study

private def effort (plan : Plan) : Term limits → Effort
  | .sweep .. => match plan with
      | .direct => ⟨197, 105, 0⟩
      | .facts => ⟨97, 43, 0⟩
      | _ => ⟨19, 5, 0⟩
  | .inferAt _ .stop => ⟨104, 103, 0⟩
  | _ => match plan with
      | .factsColumn => ⟨93, 41, 0⟩
      | _ => ⟨193, 103, 0⟩

/-- Attained preparation charges, including the standing link. -/
def attained : Plan → SkillCost
  | .direct => ⟨199, 105, 0, 0, 0⟩
  | .facts => ⟨203, 103, 0, 0, 0⟩
  | .column => ⟨214, 103, 0, 0, 0⟩
  | .factsColumn => ⟨218, 103, 0, 0, 0⟩

theorem prepares (plan : Plan) : DAG.Prepares weights capacity (organization plan) (attained plan) := by
  refine ⟨entry_learned plan, fits plan, effort plan, ?_, ?_⟩
  · intro term member
    cases plan
    · change term ∈ [sweepTerm] at member
      obtain rfl := List.mem_singleton.mp member
      exact directSweep
    · change term ∈ [factTerm, sweepTerm] at member
      simp only [List.mem_cons, List.mem_singleton] at member
      rcases member with rfl | rfl
      · exact studyFact
      · exact factsSweep
    · change term ∈ [columnTerm, sweepTerm] at member
      simp only [List.mem_cons, List.mem_singleton] at member
      rcases member with rfl | rfl
      · exact studyColumn
      · exact columnSweep
    · change term ∈ [factTerm, columnTerm, sweepTerm] at member
      simp only [List.mem_cons, List.mem_singleton] at member
      rcases member with rfl | rfl | rfl
      · exact studyFact
      · exact bothColumn
      · exact bothSweep
  · cases plan <;> rfl

/-- Every preparation serves the same semantic task from the same worksheet convention,
at any shared recognition law. -/
theorem solves (plan : Plan) (law : Overlap.Law) :
    Study.Solves InkAdditionRepresentation.canonical weights law (organization plan).memory := by
  intro tag displayed
  obtain ⟨input, shown, same⟩ :=
    (InkAdditionRepresentation.canonical tag).ofDisplay_valid_display displayed
  obtain ⟨output, trace, ran, answer⟩ := solves_addition input
  obtain ⟨actual, _, guaranteed⟩ :=
    ofCode_guarantees (prices := weights) (law := law) ran (entry_learned plan) rfl
  refine ⟨?_, ?_⟩
  · rw [← shown]
    exact guaranteed.1
  · intro billed board submitted
    rw [← shown] at submitted
    obtain ⟨rfl, _⟩ := guaranteed.2 billed board submitted
    exact ⟨input.1 + input.2, answer, rfl⟩

theorem feasible (plan : Plan) (law : Overlap.Law) :
    DAG.Feasible InkAdditionRepresentation.canonical weights law capacity (organization plan)
      (Study.checks InkAdditionRepresentation.canonical weights law (organization plan).memory
        (attained plan)) :=
  ⟨attained plan, prepares plan, solves plan law, rfl⟩

end Grade4.InkStandingAddition
