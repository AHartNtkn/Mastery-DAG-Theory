import InkMultiply
import InkReductionMotion

/-! Postfix worksheet for the frozen exact-natural expression task. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink InkDecimal InkMultiply InkBand

inductive Operator where
  | add | subtract | multiply | divide
  deriving DecidableEq, Repr

inductive Token where
  | literal (value : Nat)
  | operator (kind : Operator)
  deriving DecidableEq, Repr

def postorder : Expr → List Token
  | .literal n => [.literal n]
  | .add left right => postorder left ++ postorder right ++ [.operator .add]
  | .subtract left right => postorder left ++ postorder right ++ [.operator .subtract]
  | .multiply left right => postorder left ++ postorder right ++ [.operator .multiply]
  | .divide left right => postorder left ++ postorder right ++ [.operator .divide]

def literalWidths (tokens : List Token) : Nat :=
  (tokens.map fun
    | .literal n => InkMultiply.width n
    | .operator _ => 0).sum

@[simp] theorem literalWidths_append (left right : List Token) :
    literalWidths (left ++ right) = literalWidths left + literalWidths right := by
  simp [literalWidths]

/-- Width uses only digits already present in the syntax. -/
def worksheetWidth (e : Expr) := 1 + literalWidths (postorder e)

private theorem add_lt_capacity {a b x y : Nat}
    (ha : a < 10^x) (hb : b < 10^y)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : a + b < 10^(x+y) := by
  have ex : 10 ≤ 10^x := by
    simpa using (Nat.pow_le_pow_right (n := 10) (by decide) hx)
  have ey : 10 ≤ 10^y := by
    simpa using (Nat.pow_le_pow_right (n := 10) (by decide) hy)
  rw [Nat.pow_add]
  have hm : 10^x * 2 ≤ 10^x * 10^y := Nat.mul_le_mul_left _ (by omega)
  have hn : 10^y * 2 ≤ 10^x * 10^y := by
    rw [Nat.mul_comm (10^y) 2]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

@[simp] theorem postfix_positive (e : Expr) : 0 < literalWidths (postorder e) := by
  induction e with
  | literal n =>
    simpa [postorder, literalWidths] using InkMultiply.width_pos n
  | add l r hl hr | subtract l r hl hr | multiply l r hl hr | divide l r hl hr =>
    simp only [postorder, literalWidths_append]
    omega

private theorem lift_width {a x y : Nat} (small : a < 10^x) :
    a < 10^(x+y) :=
  Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))

theorem evaluates_capacity {e : Expr} {n : Nat} (evaluates : e.Evaluates n) :
    n < 10^(literalWidths (postorder e)) := by
  induction evaluates with
  | literal n =>
    simpa [postorder, literalWidths] using InkMultiply.width_bound n
  | @add l a r b _ _ ha hb =>
    simpa [postorder, literalWidths] using
      add_lt_capacity ha hb (postfix_positive l) (postfix_positive r)
  | @subtract l a r b _ _ _ ha _ =>
    simpa [postorder, literalWidths] using
      (lift_width (y := literalWidths (postorder r)) (a := a-b)
        (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha))
  | @multiply l a r b _ _ ha hb =>
    rw [postorder, literalWidths_append, literalWidths_append]
    simp only [literalWidths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (Nat.pow_pos (by decide))
  | @divide l a r b q _ _ positive exactDiv ha _ =>
    have quotient_le : q ≤ a := by
      calc
        q = q * 1 := by simp
        _ ≤ q * b := Nat.mul_le_mul_left q positive
        _ = a := exactDiv.symm
    simpa [postorder, literalWidths] using
      (lift_width (y := literalWidths (postorder r)) (Nat.lt_of_le_of_lt quotient_le ha))

def opcode : Operator → Glyph limits
  | .add => 11
  | .subtract => 12
  | .multiply => 13
  | .divide => 14

def tokenGlyph : Token → Glyph limits
  | .literal _ => 10
  | .operator kind => opcode kind

/-- Anchor positions leave an independent arithmetic workspace around each token. -/
def pitch (width : Nat) : Int := 4 * (width : Int) + 30
def anchor (width index : Nat) : Int := pitch width * (index : Int)

def displayTokens (width : Nat) (tokens : List Token) : Board limits :=
  { pos := (0,0)
    ink := fun (x,y) =>
      let k := (x / pitch width).toNat
      let i := x % pitch width
      if x < 0 then none else
      if y = 0 then
        if i = 0 then
          if k = tokens.length then some 15 else tokens[k]?.map tokenGlyph
        else if k < tokens.length then some 16 else none
      else if y = 1 then
        if i = 0 ∧ k < tokens.length then some 17 else none
      else if y = 2 ∧ i < (width : Int) then
        match tokens[k]? with
        | some (.literal n) => some (digitGlyph (digitAt n i.toNat))
        | _ => none
      else none }

def display (input : EvalExprInput) : Board limits :=
  displayTokens (worksheetWidth input.val) (postorder input.val)

end Grade4.InkExpr
