import InkExprStackProof
import InkExprBinary

/-! The physical worksheet invariant at the beginning of a postorder token. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

def PanelSpace (width token : Nat) (p : Site) : Prop :=
  ((p.2 ≤ -10 ∨ 13 ≤ p.2) ∧ anchor width token-(width : Int)-3 ≤ p.1 ∧
    p.1 ≤ anchor width token+2*(width : Int)) ∨
  (p.2 = 2 ∧ anchor width token ≤ p.1 ∧ p.1 ≤ anchor width token+2*(width : Int))

structure Worksheet (width : Nat) (tokens : List Token)
    (index : Nat) (stack : Stack) (remaining : List Token) (board : Board limits) : Prop where
  bound : index ≤ tokens.length
  suffix : tokens.drop index = remaining
  cursor : board.pos = (anchor width index,0)
  rail : Rail board width tokens
  routing : ∀ j, board.ink (anchor width j,1) = if j < tokens.length then some 17 else none
  completed : ∀ j, (board.ink (anchor width j,-1)).isSome = decide (j < index)
  popped : ∀ j, (board.ink (anchor width j,-2)).isSome =
    decide (j < index ∧ j ∉ stack.map Prod.fst)
  ordered : stack.Pairwise (fun a b => b.1 < a.1)
  earlier : ∀ entry ∈ stack, entry.1 < index
  values : ∀ entry ∈ stack, ∀ i ≤ width,
    board.ink (anchor width entry.1+(i : Int),2) = (paddedDigits entry.2 width)[i]?.map digitGlyph
  uncopied : ∀ j i, i ≤ width → (index ≤ j ∨ j ∈ stack.map Prod.fst) →
    board.ink (anchor width j+(i : Int),3) = none
  future : ∀ j i, index ≤ j → i ≤ width →
    board.ink (anchor width j+(i : Int),2) = (displayTokens width tokens).ink (anchor width j+(i : Int),2)
  before : ∀ j, board.ink (anchor width j-1,2) = none
  freshPanel : ∀ u v : Int, anchor width index-(width : Int)-3 ≤ u →
    (v ≤ -10 ∨ 13 ≤ v) → board.ink (u,v) = none

theorem initialWorksheet (width : Nat) (tokens : List Token) :
    Worksheet width tokens 0 [] tokens (displayTokens width tokens) := by
  refine ⟨by omega,rfl,by simp [displayTokens, anchor],display_rail _ _,(fun i => marker_display width i tokens),
    ?_,?_,by simp,by simp,by simp,?_,fun _ _ _ _ => rfl,(fun i => beforeValue_display width i tokens),?_⟩
  · intro j
    simp [displayTokens]
  · intro j
    simp [displayTokens]
  · intro j i _ _
    simp [displayTokens]
  · intro u v _ high
    simp [displayTokens, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega]

theorem Worksheet.nextToken {width index : Nat} {tokens : List Token} {stack : Stack}
    {remaining : List Token} {board : Board limits} {token : Token}
    (s : Worksheet width tokens index stack (token::remaining) board) :
    tokens[index]? = some token ∧ tokens.drop (index+1) = remaining ∧ index < tokens.length := by
  have first := congrArg (fun ts : List Token => ts[0]?) s.suffix
  have current : tokens[index]? = some token := by simpa [List.getElem?_drop] using first
  have rest := congrArg (List.drop 1) s.suffix
  have inside : index < tokens.length := List.getElem?_eq_some_iff.mp current |>.1
  exact ⟨current,by simpa [List.drop_drop] using rest,inside⟩

theorem Worksheet.seesPending {width index : Nat} {tokens : List Token} {stack : Stack}
    {remaining : List Token} {board : Board limits} {token : Token}
    (s : Worksheet width tokens index stack (token::remaining) board) :
    sees board (.occupied tokenPort) = true := by
  simp [sees, sample, s.cursor, shift, s.routing, s.nextToken.2.2]

theorem Worksheet.seesEnd {width index : Nat} {tokens : List Token} {stack : Stack}
    {board : Board limits} (s : Worksheet width tokens index stack [] board) :
    sees board (.occupied tokenPort) = false := by
  have length := congrArg List.length s.suffix
  have atEnd : index = tokens.length := by simp at length; have := s.bound; omega
  simp [sees, sample, s.cursor, shift, s.routing, atEnd]

theorem Worksheet.binaryCue {width index lhs rhs left right : Nat} {tokens remaining : List Token}
    {stack : Stack} {board : Board limits} {op : Operator}
    (s : Worksheet width tokens index ((rhs,right)::(lhs,left)::stack) (.operator op::remaining) board) :
    BinaryCue board width lhs rhs index tokens left right := by
  have lhsBefore : lhs < rhs := by
    have ordered := List.pairwise_cons.mp s.ordered
    exact ordered.1 (lhs,left) (by simp)
  have rhsBefore : rhs < index := s.earlier (rhs,right) (by simp)
  have lhsLive : lhs ∈ (((rhs,right)::(lhs,left)::stack).map Prod.fst) := by simp
  have rhsLive : rhs ∈ (((rhs,right)::(lhs,left)::stack).map Prod.fst) := by simp
  have others (i : Nat) (range : lhs < i) (edge : i ≠ rhs) :
      i ∉ (((rhs,right)::(lhs,left)::stack).map Prod.fst) := by
    intro member
    obtain ⟨entry, located, rfl⟩ := List.mem_map.mp member
    rcases List.mem_cons.mp located with Same | located
    · simp [Same] at edge
    · rcases List.mem_cons.mp located with same | older
      · simp [same] at range
      · have h := (List.pairwise_cons.mp (List.pairwise_cons.mp s.ordered).2).1 entry older
        omega
  refine ⟨⟨lhsBefore,rhsBefore,s.nextToken.2.2⟩,s.cursor,?_,?_,?_,?_,?_⟩
  · refine ⟨s.rail, fun i _ _ => s.completed i, ?_, ?_, ?_⟩
    · intro i lo hi
      rw [s.popped i]
      by_cases same : i = rhs
      · subst i
        simp
      · have no : lhs < i := by omega
        rw [decide_eq_true (show (i < index ∧ i ∉ (((rhs,right)::(lhs,left)::stack).map Prod.fst)) from
          ⟨hi,others i no same⟩), decide_eq_true (show rhs < i by omega)]
    · intro i hi
      exact s.values (rhs,right) (by simp) i (by simpa using hi)
    · intro i hi
      rw [s.uncopied rhs i (by simpa using hi) (Or.inr rhsLive)]
      simp
  · exact s.values (lhs,left) (by simp)
  · intro i hi
    exact s.uncopied lhs i hi (Or.inr lhsLive)
  · intro i lo hi
    rw [s.popped i]
    by_cases same : i = lhs
    · subst i
      simp
    · rw [decide_eq_true (show (i < index ∧ i ∉ (((rhs,right)::(lhs,left)::stack).map Prod.fst)) from
        ⟨by omega, others i (by omega) (by omega)⟩), decide_eq_true (show lhs < i by omega)]
  · intro i _ _
    exact s.completed i

end Grade4.InkExpr
