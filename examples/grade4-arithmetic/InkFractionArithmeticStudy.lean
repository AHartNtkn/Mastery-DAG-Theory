import InkFractionArithmetic
import InkReductionStudy
import InkFractionWorksheetProof

/-! Preparation of the fraction worksheets from literal shared procedures. -/

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

namespace Grade4.InkFractionArithmetic
open Ink Ink.Preparation Ink.Procedure InkDecimal
open InkDivide (coldCharge)
open InkReduction (scheduled cost prepares append_assoc append_stop)

theorem denominator_handoff_direct {mastered : Code limits → Prop} :
    Achievable weights mastered denominatorAndHandoff 4524 107 :=
  ⟨_,.refl _,InkDivide.derives_cold _ _⟩

def denominatorBlocks : List (Code limits × Bool) :=
  [(append reachRawHeaders enterDenominatorPanel,false),(InkMultiply.program,true),(shipProducts,false)]

private theorem denominatorShape : scheduled denominatorBlocks = denominatorAndHandoff := by
  simp [scheduled,denominatorBlocks,denominatorAndHandoff,InkGcd.seq,append_assoc,append_stop]

/-- The charged panel routing invokes ordinary multiplication once, with the
same available procedure already used for whole-number multiplication. -/
theorem denominator_after_multiply {mastered : Code limits → Prop}
    (multiplication : Available mastered InkMultiply.program) :
    Achievable weights mastered denominatorAndHandoff (cost denominatorBlocks).1 (cost denominatorBlocks).2 := by
  let input : FractionForm × FractionForm := (⟨1,2,by decide⟩,⟨1,3,by decide⟩)
  obtain ⟨out,acts,ran,_,_⟩ := fraction_operands_runs input .add (by intro impossible; contradiction)
  change Runs (append (InkFractionNumerator.numeratorProgram .add) denominatorAndHandoff)
    (display input) (out,true) acts at ran
  rcases runs_append.mp ran with declined | ⟨middle,front,tail,first,second,_⟩
  · simp at declined
  · have known (code : Code limits) (member : (code,true) ∈ denominatorBlocks) :
        Available mastered code := by
      simp only [denominatorBlocks,List.mem_cons,Prod.mk.injEq,Bool.true_eq_false,and_false,
        and_true,false_or,List.not_mem_nil,or_false] at member
      exact member ▸ multiplication
    have witness := prepares denominatorBlocks known (Completed denominatorAndHandoff) middle out tail
      ⟨(out,true),tail,second⟩ (by rwa [denominatorShape])
    exact ⟨denominatorAndHandoff,.refl _,denominatorShape ▸ witness⟩

private def wholeTransport : Code limits :=
  InkGcd.seq [rewindProduct false, ferry false true, rewindProduct false,
    ferry true false, finishOperands]

def wholeBlocks : List (Code limits × Bool) :=
  [(InkMultiply.program,true),(wholeTransport,false),(InkReduction.reduce,true)]

private theorem wholeShape : scheduled wholeBlocks = wholeProgram := by
  simp [scheduled,wholeBlocks,wholeProgram,wholeOperandsProgram,wholeTransport,InkGcd.seq,append_assoc,append_stop]

/-- Mastered multiplication and reduction are executed verbatim. The transport
between them is charged as new preparation. -/
theorem whole_after_multiply_and_reduce {mastered : Code limits → Prop}
    (multiplication : Available mastered InkMultiply.program)
    (reduction : Available mastered InkReduction.reduce)
    (completed : ∃ input : FractionForm × Nat, ∃ out actions,
      Runs wholeProgram (wholeDisplay input) (out,true) actions) :
    Achievable weights mastered wholeProgram (cost wholeBlocks).1 (cost wholeBlocks).2 := by
  obtain ⟨input,out,actions,ran⟩ := completed
  have known (code : Code limits) (member : (code,true) ∈ wholeBlocks) : Available mastered code := by
    simp only [wholeBlocks,List.mem_cons,Prod.mk.injEq,Bool.true_eq_false,and_false,
      and_true,false_or,List.not_mem_nil,or_false] at member
    rcases member with h | h
    · exact h ▸ multiplication
    · exact h ▸ reduction
  have witness := prepares wholeBlocks known (Completed wholeProgram) (wholeDisplay input) out actions
    ⟨(out,true),actions,ran⟩ (by rwa [wholeShape])
  exact ⟨wholeProgram,.refl _,wholeShape ▸ witness⟩

def twoFractionBlocks (op : InkFractionNumerator.Operation) : List (Code limits × Bool) :=
  [(InkFractionCompare.pairedProducts,true),(InkFractionNumerator.combine op,true),
    (denominatorAndHandoff,true),(InkReduction.reduce,true)]

private theorem twoFractionShape (op : InkFractionNumerator.Operation) :
    scheduled (twoFractionBlocks op) = program op := by
  simp [scheduled,twoFractionBlocks,program,operandsProgram,InkFractionNumerator.numeratorProgram,append_assoc,append_stop]

/-- Both variants share cross-product preparation, denominator computation and
routing, and reduction. Each variant also invokes its own mastered numerator combination. -/
theorem two_fraction_after_shared_procedures {mastered : Code limits → Prop}
    (op : InkFractionNumerator.Operation)
    (products : Available mastered InkFractionCompare.pairedProducts)
    (numerator : Available mastered (InkFractionNumerator.combine op))
    (routing : Available mastered denominatorAndHandoff)
    (reduction : Available mastered InkReduction.reduce)
    (completed : ∃ input : FractionForm × FractionForm, ∃ out actions,
      Runs (program op) (display input) (out,true) actions) :
    Achievable weights mastered (program op) (cost (twoFractionBlocks op)).1 (cost (twoFractionBlocks op)).2 := by
  obtain ⟨input,out,actions,ran⟩ := completed
  have known (code : Code limits) (member : (code,true) ∈ twoFractionBlocks op) : Available mastered code := by
    simp only [twoFractionBlocks,List.mem_cons,Prod.mk.injEq,Bool.true_eq_false,and_false,
      and_true,false_or,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h
    · exact h ▸ products
    · exact h ▸ numerator
    · exact h ▸ routing
    · exact h ▸ reduction
  have witness := prepares (twoFractionBlocks op) known (Completed (program op)) (display input) out actions
    ⟨(out,true),actions,ran⟩ (by rwa [twoFractionShape])
  exact ⟨program op,.refl _,twoFractionShape op ▸ witness⟩

/-- Decimal conversion writes its denominator, then invokes the mastered reducer. -/
theorem decimal_after_reduction {mastered : Code limits → Prop}
    (known : Available mastered InkReduction.reduce)
    (completed : ∃ input : DecimalForm, ∃ out actions,
      Runs InkReduction.decimalToFraction (InkReduction.decimalDisplay input) (out,true) actions) :
    Achievable weights mastered InkReduction.decimalToFraction 7323 14 := by
  let blocks := [(InkReduction.denominatorSweep,false),(InkReduction.reduce,true)]
  have shape : scheduled blocks = InkReduction.decimalToFraction := by
    simp [blocks,scheduled,InkReduction.decimalToFraction,append_stop]
  have available (code : Code limits) (member : (code,true) ∈ blocks) : Available mastered code := by
    simp [blocks] at member
    exact member ▸ known
  obtain ⟨input,out,actions,ran⟩ := completed
  have proof := prepares blocks available (Completed InkReduction.decimalToFraction) _ out actions
    ⟨(out,true),actions,ran⟩ (by rwa [shape])
  exact ⟨_,.refl _,shape ▸ proof⟩

end Grade4.InkFractionArithmetic
