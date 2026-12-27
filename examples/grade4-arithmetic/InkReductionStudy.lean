import InkReductionQuotient
import InkDividePreparation

/-! Preparation charges for the actual quotient and GCD calls in reduction. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal
open InkDivide (coldCharge cold_before_witness)

theorem append_assoc (a b c : Code limits) :
    append (append a b) c = append a (append b c) := by
  induction a <;> simp [append, *]

theorem append_stop (code : Code limits) : append code .stop = code := by
  induction code <;> simp [append, *]

def scheduled (blocks : List (Code limits × Bool)) : Code limits :=
  blocks.foldr (fun entry code => append entry.1 code) .stop

def cost (blocks : List (Code limits × Bool)) : Nat × Nat :=
  blocks.foldr (fun (code,reuse) totals =>
    let charge := if reuse then (physicalWork weights code,physicalPeak weights code) else coldCharge code
    (charge.1+totals.1,max charge.2 totals.2)) (0,0)

theorem prepares {mastered : Code limits → Prop} (blocks : List (Code limits × Bool))
    (known : ∀ code, (code,true) ∈ blocks → Available mastered code)
    (scope : Board limits → Prop) (input output : Board limits) (actions : List (Action limits))
    (entered : scope input) (ran : Runs (scheduled blocks) input (output,true) actions) :
    Derives weights mastered scope (scheduled blocks) (cost blocks).1 (cost blocks).2 := by
  induction blocks generalizing scope input output actions with
  | nil => exact .stop
  | cons entry rest ih =>
    obtain ⟨front,reuse⟩ := entry
    change Runs (append front (scheduled rest)) input (output,true) actions at ran
    rcases runs_append.mp ran with declined | ⟨middle,first,later,firstRan,laterRan,_⟩
    · simp at declined
    · have tailKnown (code : Code limits) (member : (code,true) ∈ rest) :
          Available mastered code := known code (.tail _ member)
      cases reuse with
      | false =>
        have ⟨fuel, trace, checked⟩ := firstRan
        have evaluation := eval_iff_exists_actions.mpr ⟨first,checked⟩
        have proof := cold_before_witness front (scheduled rest) scope input middle fuel trace
          entered evaluation (cost rest).1 (cost rest).2
          (fun arrived actual => ih tailKnown arrived middle output later actual laterRan)
        exact proof
      | true =>
        have here : After scope front middle := ⟨input,first,entered,firstRan⟩
        have proof := Derives.reuse (show ∃ board, scope board from ⟨input,entered⟩)
          (known front (by simp)) (ih tailKnown _ middle output later here laterRan)
        exact proof

private def reductionBlocks : List (Code limits × Bool) := [
  (load,false), (InkGcd.program,true), (recoverDivisor,false),
  (measureStage,false), (stageDivisor,false), (stageDividend,false), (stageFinal,false),
  (InkDivide.program,true), (saveNumerator,false), (stageDenominator,false),
  (InkDivide.program,true), (saveDenominator,false)
]

private theorem reductionShape : scheduled reductionBlocks = reduce := by
  simp [scheduled, reductionBlocks, reduce, findDivisor, divideNumerator, divideDenominator,
    InkGcd.seq, append_assoc, append]

private theorem reductionKnown {mastered : Code limits → Prop}
    (gcd : Available mastered InkGcd.program) (division : Available mastered InkDivide.program) :
    ∀ code, (code,true) ∈ reductionBlocks → Available mastered code := by
  intro code member
  simp only [reductionBlocks, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false,
    and_false, and_true, false_or, List.not_mem_nil, or_false] at member
  rcases member with h | h | h <;> subst code
  · exact gcd
  · exact division
  · exact division

/-- A successful execution witnesses all three reuse sites. The charge includes
every cold ferry, guide scan, and quotient setup. -/
theorem reduction_after_gcd_and_division {mastered : Code limits → Prop}
    (gcd : Available mastered InkGcd.program) (division : Available mastered InkDivide.program)
    (completed : ∃ input out actions, Runs reduce input (out,true) actions) :
    Achievable weights mastered reduce 8528 16 := by
  obtain ⟨input,out,actions,ran⟩ := completed
  have prepared : Derives weights mastered (Completed reduce) (scheduled reductionBlocks)
      (cost reductionBlocks).1 (cost reductionBlocks).2 :=
    prepares reductionBlocks (reductionKnown gcd division) _ input out actions
      ⟨(out,true),actions,ran⟩ (by rwa [reductionShape])
  exact ⟨reduce, Equivalent.refl _, reductionShape ▸ prepared⟩

private def decimalBlocks : List (Code limits × Bool) :=
  (denominatorSweep,false) :: reductionBlocks

private theorem decimalShape : scheduled decimalBlocks = decimalToFraction := by
  change append denominatorSweep (scheduled reductionBlocks) = _
  rw [reductionShape]
  rfl

/-- The decimal procedure commits to the same calls after its cold place sweep. -/
theorem decimal_after_gcd_and_division {mastered : Code limits → Prop}
    (gcd : Available mastered InkGcd.program) (division : Available mastered InkDivide.program)
    (completed : ∃ input out actions, Runs decimalToFraction input (out,true) actions) :
    Achievable weights mastered decimalToFraction 8567 16 := by
  obtain ⟨input,out,actions,ran⟩ := completed
  have known (code : Code limits) (inPlan : (code,true) ∈ decimalBlocks) :
      Available mastered code := by
    simp [decimalBlocks] at inPlan
    exact reductionKnown gcd division code inPlan
  have prepared : Derives weights mastered (Completed decimalToFraction) (scheduled decimalBlocks)
      (cost decimalBlocks).1 (cost decimalBlocks).2 :=
    prepares decimalBlocks known _ input out actions
      ⟨(out,true),actions,ran⟩ (by rwa [decimalShape])
  exact ⟨decimalToFraction, Equivalent.refl _, decimalShape ▸ prepared⟩

theorem reduction_cold {mastered : Code limits → Prop} :
    Achievable weights mastered reduce 9774 111 :=
  ⟨reduce, Equivalent.refl _, InkDivide.derives_cold reduce _⟩

theorem decimal_reduction_cold {mastered : Code limits → Prop} :
    Achievable weights mastered decimalToFraction 9813 111 :=
  ⟨decimalToFraction, Equivalent.refl _, InkDivide.derives_cold decimalToFraction _⟩

end Grade4.InkReduction
