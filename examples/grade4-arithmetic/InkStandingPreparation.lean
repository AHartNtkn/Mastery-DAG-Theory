import InkStandingDispatch
import InkDAG

/-! A finite preparation for the signed Grade 4 controller. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel

private theorem derive_code (prices : Weights) (earlier resulting : Memory limits)
    (code : Code limits) (scope : Study.Scope limits) :
    ∃ learned work peak, Study.Derives prices earlier resulting .study scope (Term.ofCode code) learned work peak := by
  classical
  induction code generalizing scope with
  | stop => exact ⟨_, _, _, .stop⟩
  | move step tail ih =>
    obtain ⟨_, _, _, derived⟩ := ih (fun board =>
      ∃ input, scope input ∧ board = { input with pos := shift input.pos step.val })
    exact ⟨_, _, _, .move derived⟩
  | inferAt table tail ih =>
    obtain ⟨_, _, _, derived⟩ := ih (fun board =>
      ∃ input, scope input ∧ fill table input = some board)
    exact ⟨_, _, _, .lookup derived⟩
  | require sensor tail ih =>
    cases sensor with
    | occupied offset =>
      obtain ⟨_, _, _, derived⟩ := ih (fun board => scope board ∧ sees board (.occupied offset) = true)
      exact ⟨_, _, _, .occupied derived⟩
    | isGlyph offset glyph =>
      let sensor : Sensor limits := .isGlyph offset glyph
      let cases := glyphCases offset glyph
      let arms : {s // s ∈ cases.samples} → Term limits := fun _ => Term.ofCode tail
      obtain ⟨learned, work, peak, derived⟩ := ih (Study.ArmScope scope cases arms (Term.ofCode tail))
      have allowed : BranchAllowed (sensorField sensor) cases arms :=
        .inr ⟨offset, glyph, Term.ofCode tail, rfl⟩
      have acquired (term : Term limits) (member : term ∈ Study.distinctArms cases arms) :
          Study.Derives prices earlier resulting .study
            (Study.ArmScope scope cases arms term) term learned work peak := by
        simp only [Study.distinctArms, List.mem_eraseDups] at member
        obtain ⟨_, _, same⟩ := List.mem_map.mp member
        change Term.ofCode tail = term at same
        subst term
        exact derived
      exact ⟨_, _, _, .branch (learned := fun _ => learned) (work := fun _ => work) (peak := fun _ => peak) allowed acquired⟩
  | sweep sensor body tail inner next =>
    obtain ⟨_, _, _, bodyStudy⟩ := inner (fun board =>
      Study.SweepHead resulting scope sensor (Term.ofCode body) board ∧ sees board sensor = true)
    obtain ⟨_, _, _, restStudy⟩ := next (fun board =>
      Study.SweepHead resulting scope sensor (Term.ofCode body) board ∧ sees board sensor = false)
    exact ⟨_, _, _, .sweep bodyStudy restStudy⟩

private theorem derive_move (prices : Weights) (earlier resulting : Memory limits)
    (body : Term limits) (step : UnitStep) (scope : Study.Scope limits)
    (tail : ∀ next : Study.Scope limits, ∃ learned work peak,
      Study.Derives prices earlier resulting .study next body learned work peak) :
    ∃ learned work peak, Study.Derives prices earlier resulting .study scope (.move step body) learned work peak := by
  obtain ⟨_, _, _, prepared⟩ := tail (fun board =>
    ∃ input, scope input ∧ board = { input with pos := shift input.pos step.val })
  exact ⟨_, _, _, .move prepared⟩

private theorem derive_approach (prices : Weights) (earlier resulting : Memory limits)
    (code : Code limits) (scope : Study.Scope limits) :
    ∃ learned work peak, Study.Derives prices earlier resulting .study scope
      (approach (Term.ofCode code)) learned work peak := by
  unfold approach
  apply derive_move
  intro next
  apply derive_move
  intro last
  apply derive_move
  exact derive_code prices earlier resulting code

private theorem derive_controller (prices : Weights) (earlier resulting : Memory limits)
    (program : Tag → Code limits) (scope : Study.Scope limits) :
    ∃ learned work peak, Study.Derives prices earlier resulting .study scope
      (controller program) learned work peak := by
  classical
  have acquired (term : Term limits)
      (member : term ∈ Study.distinctArms operationCases (arm program)) :
      ∃ learned work peak, Study.Derives prices earlier resulting .study
        (Study.ArmScope scope operationCases (arm program) term) term learned work peak := by
    simp only [Study.distinctArms, List.mem_eraseDups] at member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    have shape : (∃ tag, arm program entry = approach (Term.ofCode (program tag))) ∨
        arm program entry = .decline := by
      unfold arm
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr rfl
    rcases shape with ⟨tag, equation⟩ | equation
    · rw [equation]
      exact derive_approach prices earlier resulting (program tag) _
    · rw [equation]
      exact ⟨_, _, _, .decline⟩
  let learned (term : Term limits) :=
    if member : term ∈ Study.distinctArms operationCases (arm program) then
      (acquired term member).choose else []
  let work (term : Term limits) :=
    if member : term ∈ Study.distinctArms operationCases (arm program) then
      (acquired term member).choose_spec.choose else 0
  let peak (term : Term limits) :=
    if member : term ∈ Study.distinctArms operationCases (arm program) then
      (acquired term member).choose_spec.choose_spec.choose else 0
  have prepared (term : Term limits)
      (member : term ∈ Study.distinctArms operationCases (arm program)) :
      Study.Derives prices earlier resulting .study (Study.ArmScope scope operationCases (arm program) term)
        term (learned term) (work term) (peak term) := by
    simpa only [learned, work, peak, dite_eq_left member] using
      (acquired term member).choose_spec.choose_spec.choose_spec
  exact ⟨_, _, _, .branch (learned := learned) (work := work) (peak := peak) (branch_allowed program) prepared⟩

/-- The standing controller can be acquired as a single written term. -/
def organizationFor (program : Tag → Code limits) : DAG.Organization limits where
  vertices := [controller program]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ absent => absent.elim
  irrefl := fun _ absent => absent
  trans := fun _ _ _ absent _ => absent

private theorem fits_address_count (memory : Memory limits) :
    Ink.Control.Fits memory.addresses.length memory := by
  classical
  let encode (address : {value // value ∈ memory.addresses}) : Fin memory.addresses.length :=
    ⟨memory.addresses.idxOf address.val, List.idxOf_lt_length_iff.mpr address.property⟩
  refine ⟨encode, ?_⟩
  intro a b same
  apply Subtype.ext
  have index : memory.addresses.idxOf a.val = memory.addresses.idxOf b.val :=
    congrArg Fin.val same
  have foundA := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a.property)
  have foundB := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr b.property)
  simpa only [index, foundB] using foundA.symm

/-- The standing term can be learned from nothing at a finite effort. -/
theorem prepares_controller (prices : Weights) (program : Tag → Code limits) :
    ∃ cost, DAG.Prepares prices ((organizationFor program).memory (controller program)).addresses.length
      (organizationFor program) cost := by
  have learns : ∃ effort, Study.LearnsAt prices ((organizationFor program).ancestors (controller program))
      (controller program) effort := by
    obtain ⟨learned, work, peak, acquisition⟩ := derive_controller prices _ _ program _
    exact ⟨_, learned, work, peak, acquisition, rfl⟩
  obtain ⟨effort, learned⟩ := learns
  refine ⟨_, fits_address_count _, fun _ => effort, ?_, rfl⟩
  intro term member
  obtain rfl := List.mem_singleton.mp member
  exact learned

end Grade4.Standing
