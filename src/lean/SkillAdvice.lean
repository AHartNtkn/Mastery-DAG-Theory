import Advice
import SkillModel

/-!
Request-level selection of whole-domain methods at a fixed mastery state.
The selector's observation and the allowable charge for each input are external
parameters. The sender and selector range over arbitrary functions. The result
concerns the existence of a method choice and the size of the advice alphabet.
-/

set_option autoImplicit false

namespace SkillModel

variable {Program Display Key Cue Request Observation Tag : Type}
  {Input Output : Tag → Type}
  {tasks : ∀ tag, Contracts.Task (Input tag) (Output tag)}
  (computation : Computation Display Program Key) (weights : Weights)
  (curriculum : Curriculum Program Cue) (cueOf : Tag → Cue)
  (ports : ∀ tag, Contracts.Port (tasks tag) Display Display)
  (mastered : MasteryState Program)
  (tagOf : Request → Tag)
  (limit : (request : Request) → Input (tagOf request) → SkillCost)
  (observe : Request → Observation)

/-- At this mastery state a method is acceptable for a request when every input
has a checked call whose assessment charge lies within its limit. -/
def AcceptsMethod (request : Request) (method : Method Program) : Prop :=
  ∀ input, ∃ charge,
    Contracts.call (toInterpreter computation weights curriculum cueOf ports)
      mastered (tagOf request) method input = some charge ∧
      SkillCost.le charge (limit request input)

local notation "acceptable" =>
  AcceptsMethod computation weights curriculum cueOf ports mastered tagOf limit

/-- An observation-indexed selector with one symbol per request suffices exactly
when every observation class has a hitting set of whole-domain methods within
the symbol budget. -/
theorem advice_iff_hittingSets {symbols : Nat} :
    Advice.Sufficient observe acceptable symbols ↔
      Advice.HasHittingSets observe acceptable symbols :=
  Advice.sufficient_iff_hittingSets observe acceptable

/-- A family sharing a selector observation needs at least one symbol per
member if each pair has inputs with the same display and disjoint accepted
submissions. A fixed method plays identically from the same display. -/
theorem advice_symbols_ge_of_conflicting_displays {symbols size : Nat}
    (sufficient : Advice.Sufficient observe acceptable symbols)
    (requests : Fin size → Request) (observation : Observation)
    (sameObservation : ∀ index, observe (requests index) = observation)
    (conflict : ∀ left right, left ≠ right →
      ∃ (first : Input (tagOf (requests left))) (second : Input (tagOf (requests right))),
        (ports (tagOf (requests left))).display first =
          (ports (tagOf (requests right))).display second ∧
        ∀ submission,
          (tasks (tagOf (requests left))).accepts first ((ports (tagOf (requests left))).readout submission) →
          ¬ (tasks (tagOf (requests right))).accepts second ((ports (tagOf (requests right))).readout submission)) :
    size ≤ symbols := by
  apply Advice.symbols_ge_of_incompatible observe acceptable sufficient requests observation sameObservation
  intro left right different method acceptsLeft acceptsRight
  obtain ⟨first, second, displayed, rejects⟩ := conflict left right different
  obtain ⟨_, leftCall, _⟩ := acceptsLeft first
  obtain ⟨_, rightCall, _⟩ := acceptsRight second
  obtain ⟨_, submission, _, _, leftPlay, leftAccepted, _⟩ := (exact_toPortCandidate_call computation weights curriculum cueOf ports
    (fun (_ : Unit) => mastered)).mp leftCall
  obtain ⟨_, otherSubmission, _, _, rightPlay, rightAccepted, _⟩ := (exact_toPortCandidate_call computation weights curriculum cueOf ports
    (fun (_ : Unit) => mastered)).mp rightCall
  rw [displayed, rightPlay] at leftPlay
  have sameSubmission : otherSubmission = submission := congrArg Prod.fst (Option.some.inj leftPlay)
  exact rejects otherSubmission (sameSubmission.symm ▸ leftAccepted) rightAccepted

end SkillModel
