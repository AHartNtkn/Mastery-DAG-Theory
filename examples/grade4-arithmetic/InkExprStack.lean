import InkExprDigits

/-! The semantic stack invariant for the postorder expression walk. -/

set_option autoImplicit false

namespace Grade4.InkExpr

inductive Applies : Operator → Nat → Nat → Nat → Prop where
  | add (left right : Nat) : Applies .add left right (left+right)
  | subtract {left right : Nat} (nonnegative : right ≤ left) :
      Applies .subtract left right (left-right)
  | multiply (left right : Nat) : Applies .multiply left right (left*right)
  | divide {left right quotient : Nat} (positive : 0 < right) (exactDiv : left = quotient*right) :
      Applies .divide left right quotient

/-- A completed stack value is tied to the syntax position that wrote it. -/
abbrev Stack := List (Nat × Nat)

inductive StackWalk (width : Nat) : Nat → Stack → List Token → Nat → Stack → Prop where
  | endOfInput (index : Nat) (stack : Stack) : StackWalk width index stack [] index stack
  | literal {i j a : Nat} {stack rest : Stack} {tokens : List Token} (small : a < 10^width)
      (walk : StackWalk width (i+1) ((i,a)::stack) tokens j rest) :
      StackWalk width i stack (.literal a :: tokens) j rest
  | operator {i j leftIndex rightIndex a b c : Nat} {stack rest : Stack}
      {tokens : List Token} {kind : Operator}
      (leftSmall : a < 10^width) (rightSmall : b < 10^width) (resultSmall : c < 10^width)
      (valid : Applies kind a b c)
      (walk : StackWalk width (i+1) ((i,c)::stack) tokens j rest) :
      StackWalk width i ((rightIndex,b)::(leftIndex,a)::stack) (.operator kind :: tokens) j rest

/-- The walk visits the syntax in order. It carries no hidden intermediate values in its input. -/
theorem StackWalk.append {width i j k : Nat} {before middle after : Stack} {left right : List Token}
    (h : StackWalk width i before left j middle) (tail : StackWalk width j middle right k after) :
    StackWalk width i before (left ++ right) k after := by
  induction h with
  | endOfInput => exact tail
  | literal small _ ih => exact .literal small (ih tail)
  | operator leftSmall rightSmall resultSmall valid _ ih =>
    exact .operator leftSmall rightSmall resultSmall valid (ih tail)

theorem postorder_nonempty (e : Expr) : postorder e ≠ [] := by
  cases e <;> simp [postorder]

private theorem subtree_width {e : Expr} {n w : Nat} (h : e.Evaluates n)
    (fits : literalWidths (postorder e) ≤ w) : n < 10^w :=
  Nat.lt_of_lt_of_le (evaluates_capacity h) (Nat.pow_le_pow_right (by decide) fits)

private theorem postorder_binary {e left right : Expr} {a b c w : Nat} {kind : Operator}
    (hLeft : left.Evaluates a) (hRight : right.Evaluates b) (h : e.Evaluates c)
    (op : Applies kind a b c)
    (shape : postorder e = postorder left ++ postorder right ++ [.operator kind])
    (fits : literalWidths (postorder e) ≤ w)
    (leftWalk : ∀ i stack, literalWidths (postorder left) ≤ w →
      StackWalk w i stack (postorder left) (i+(postorder left).length)
        ((i+(postorder left).length-1,a)::stack))
    (rightWalk : ∀ i stack, literalWidths (postorder right) ≤ w →
      StackWalk w i stack (postorder right) (i+(postorder right).length)
        ((i+(postorder right).length-1,b)::stack))
    (i : Nat) (stack : Stack) :
    StackWalk w i stack (postorder e) (i+(postorder e).length)
      ((i+(postorder e).length-1,c)::stack) := by
  have leftFits : literalWidths (postorder left) ≤ w := by
    rw [shape, literalWidths_append, literalWidths_append] at fits
    omega
  have rightFits : literalWidths (postorder right) ≤ w := by
    rw [shape, literalWidths_append, literalWidths_append] at fits
    omega
  have main := (leftWalk i stack leftFits).append
    (rightWalk (i+(postorder left).length) _ rightFits)
  have instruction : StackWalk w (i+(postorder left).length+(postorder right).length)
      ((i+(postorder left).length+(postorder right).length-1,b)::(i+(postorder left).length-1,a)::stack) [.operator kind] (i+(postorder e).length) ((i+(postorder e).length-1,c)::stack) := by
    refine .operator (subtree_width hLeft leftFits) (subtree_width hRight rightFits)
      (subtree_width h fits) op ?_
    simp [shape, Nat.add_assoc]
    exact .endOfInput _ _
  have output := main.append instruction
  rw [← shape] at output
  exact output

theorem postorder_walk {e : Expr} {n w : Nat} (evaluates : e.Evaluates n)
    (fits : literalWidths (postorder e) ≤ w) (i : Nat) (stack : Stack) :
    StackWalk w i stack (postorder e) (i+(postorder e).length)
      ((i+(postorder e).length-1,n)::stack) := by
  induction evaluates generalizing i stack with
  | literal n =>
    have small := subtree_width (.literal n) fits
    simpa [postorder] using
      (StackWalk.literal (i := i) (a := n) (stack := stack) small
        (.endOfInput (i+1) ((i,n)::stack)))
  | @add left a right b leftEval rightEval leftIH rightIH =>
    exact postorder_binary leftEval rightEval (.add leftEval rightEval) (.add _ _)
      rfl fits (fun i stack fits => leftIH fits i stack)
      (fun i stack fits => rightIH fits i stack) i stack
  | @subtract left a right b leftEval rightEval nonnegative leftIH rightIH =>
    exact postorder_binary leftEval rightEval (.subtract leftEval rightEval nonnegative) (.subtract nonnegative)
      rfl fits (fun i stack fits => leftIH fits i stack)
      (fun i stack fits => rightIH fits i stack) i stack
  | @multiply left a right b leftEval rightEval leftIH rightIH =>
    exact postorder_binary leftEval rightEval (.multiply leftEval rightEval) (.multiply _ _)
      rfl fits (fun i stack fits => leftIH fits i stack)
      (fun i stack fits => rightIH fits i stack) i stack
  | @divide left a right b q leftEval rightEval positive exactDiv leftIH rightIH =>
    exact postorder_binary leftEval rightEval (.divide leftEval rightEval positive exactDiv) (.divide positive exactDiv)
      rfl fits (fun i stack fits => leftIH fits i stack)
      (fun i stack fits => rightIH fits i stack) i stack

end Grade4.InkExpr
