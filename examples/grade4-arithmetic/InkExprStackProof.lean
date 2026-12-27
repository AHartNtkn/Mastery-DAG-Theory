import InkExprStack
import InkExprControlProof

/-! Connect stack evaluation to the finite Ink controller through its token transitions. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal

theorem checkedStackWalk {width i j : Nat} {before after : Stack} {tokens : List Token}
    (walk : StackWalk width i before tokens j after)
    (operator : Operator → Code limits) (state : Nat → Stack → List Token → Board limits → Prop)
    (entered : ∀ k stack token rest board, state k stack (token::rest) board →
      sees board (.occupied tokenPort) = true)
    (leave : ∀ k stack board, state k stack [] board → sees board (.occupied tokenPort) = false)
    (writeLiteral : ∀ k a stack rest board, a < 10^width → state k stack (.literal a :: rest) board →
      ∃ output actions, Runs (stepToken operator) board (output,true) actions ∧
        state (k+1) ((k,a)::stack) rest output)
    (writeOperator : ∀ k leftIndex rightIndex a b c kind stack rest board,
      a < 10^width → b < 10^width → c < 10^width → Applies kind a b c →
      state k ((rightIndex,b)::(leftIndex,a)::stack) (.operator kind :: rest) board →
      ∃ output actions, Runs (stepToken operator) board (output,true) actions ∧
        state (k+1) ((k,c)::stack) rest output)
    (input : Board limits) (start : state i before tokens input) :
    ∃ output actions,
      Runs (.sweep (.occupied tokenPort) (stepToken operator) .stop) input (output,true) actions ∧
      state j after [] output := by
  induction walk generalizing input with
  | endOfInput =>
    obtain ⟨actions, ran⟩ := InkDivide.repeat_stop _ _ input (leave _ _ input start)
    exact ⟨input,actions,ran,start⟩
  | @literal k j a stack rest tokens small _ ih =>
    have active := entered k stack (.literal a) tokens input start
    obtain ⟨middle, front, first, ready⟩ := writeLiteral k a stack tokens input small start
    obtain ⟨output, tail, finished, result⟩ := ih middle ready
    obtain ⟨actions, ran⟩ := InkDivide.repeat_step _ _ active ⟨front,first⟩ ⟨tail,finished⟩
    exact ⟨output,actions,ran,result⟩
  | @operator k j leftIndex rightIndex a b c stack rest tokens kind
      leftSmall rightSmall resultSmall valid _ ih =>
    have active := entered k _ (.operator kind) tokens input start
    obtain ⟨middle, front, first, ready⟩ :=
      writeOperator k leftIndex rightIndex a b c kind stack tokens input leftSmall rightSmall resultSmall valid start
    obtain ⟨output, tail, finished, result⟩ := ih middle ready
    obtain ⟨actions, ran⟩ := InkDivide.repeat_step _ _ active ⟨front,first⟩ ⟨tail,finished⟩
    exact ⟨output,actions,ran,result⟩

end Grade4.InkExpr
