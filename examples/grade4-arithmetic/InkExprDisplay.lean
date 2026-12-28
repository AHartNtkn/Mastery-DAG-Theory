import InkExprRail
import InkDisplayDigits

/-! A written expression determines its syntax tree. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink InkDecimal InkMultiply InkDisplayDigits

private def parse : List Token → List Expr → Option (List Expr)
  | [], stack => some stack
  | .literal n :: tail, stack => parse tail (.literal n :: stack)
  | .operator kind :: tail, right :: left :: stack =>
    parse tail ((match kind with
      | .add => .add left right
      | .subtract => .subtract left right
      | .multiply => .multiply left right
      | .divide => .divide left right) :: stack)
  | .operator _ :: _, _ => none

private theorem parse_postorder (expr : Expr) (tail : List Token) (stack : List Expr) :
    parse (postorder expr ++ tail) stack = parse tail (expr :: stack) := by
  induction expr generalizing tail stack with
  | literal => rfl
  | add left right ihLeft ihRight | subtract left right ihLeft ihRight
  | multiply left right ihLeft ihRight | divide left right ihLeft ihRight =>
    simp [postorder, List.append_assoc, ihLeft, ihRight, parse]

theorem postorder_injective : Function.Injective postorder := by
  intro a b equal
  have parsed := congrArg (fun tokens => parse (tokens ++ []) []) equal
  simpa only [parse_postorder, parse, Option.some.injEq, List.cons.injEq, and_true] using parsed

private theorem starts_literal (e : Expr) : ∃ n, (postorder e)[0]? = some (.literal n) := by
  induction e with
  | literal n => exact ⟨n, rfl⟩
  | add l _ ih _ | subtract l _ ih _ | multiply l _ ih _ | divide l _ ih _ =>
    obtain ⟨n, first⟩ := ih
    have positive : 0 < (postorder l).length := List.getElem?_eq_some_iff.mp first |>.choose
    exact ⟨n, by simp [postorder, List.append_assoc, List.getElem?_append_left positive, first]⟩

private theorem first_cell (e : Expr) (i n : Nat)
    (start : (postorder e)[0]? = some (.literal n))
    (below : i < pitch (worksheetWidth e)) :
    (displayTokens (worksheetWidth e) (postorder e)).ink (i, 2) =
      if i < worksheetWidth e then some (digitGlyph (digitAt n i)) else none := by
  simpa [anchor] using display_literal_cell (worksheetWidth e) 0 i (postorder e) n start below

private theorem width_eq {a b : Expr}
    (equal : displayTokens (worksheetWidth a) (postorder a) =
      displayTokens (worksheetWidth b) (postorder b)) :
    worksheetWidth a = worksheetWidth b := by
  obtain ⟨x, hx⟩ := starts_literal a
  obtain ⟨y, hy⟩ := starts_literal b
  rcases Nat.lt_trichotomy (worksheetWidth a) (worksheetWidth b) with smaller | same | larger
  · have observed := cell_eq equal (worksheetWidth a : Nat) 2
    rw [first_cell a _ x hx (by simp [pitch]; omega),
      first_cell b _ y hy (by simp [pitch]; omega)] at observed
    simp [smaller] at observed
  · exact same
  · have observed := cell_eq equal (worksheetWidth b : Nat) 2
    rw [first_cell a _ x hx (by simp [pitch]; omega),
      first_cell b _ y hy (by simp [pitch]; omega)] at observed
    simp [larger] at observed

private theorem end_distinct (token : Token) : tokenGlyph token ≠ terminator := by
  cases token with
  | literal => change (10 : Glyph limits) ≠ terminator; decide
  | operator kind => cases kind <;> decide

theorem literal_width_le {tokenList : List Token} {n : Nat} (member : Token.literal n ∈ tokenList) :
    width n ≤ literalWidths tokenList := by
  induction tokenList with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | rest
    · simp [literalWidths]
    · have smaller := ih rest
      unfold literalWidths at *
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem literal_fits {tokenList : List Token} {i n : Nat}
    (literal : tokenList[i]? = some (.literal n)) : n < 10 ^ (1 + literalWidths tokenList) := by
  have widthLe := literal_width_le (List.mem_of_getElem? literal)
  exact Nat.lt_of_lt_of_le (width_bound n) (Nat.pow_le_pow_right (by decide) (by omega))

theorem display_injective : Function.Injective display := by
  intro a b equal
  apply Subtype.ext
  apply postorder_injective
  let left := postorder a.val
  let right := postorder b.val
  let w := worksheetWidth a.val
  change displayTokens w left = displayTokens (worksheetWidth b.val) right at equal
  have widths : worksheetWidth b.val = w := (width_eq equal).symm
  rw [widths] at equal
  have railA := display_rail w left
  have railB := display_rail w right
  have lengths : left.length = right.length := by
    rcases Nat.lt_trichotomy left.length right.length with less | same | greater
    · have observed := cell_eq equal (anchor w left.length) 0
      rw [railA.token _ (by omega), railB.token _ (by omega)] at observed
      rw [ite_eq_left rfl, ite_eq_right (by omega), List.getElem?_eq_getElem less] at observed
      exact (end_distinct right[left.length] (by simpa using observed.symm)).elim
    · exact same
    · have observed := cell_eq equal (anchor w right.length) 0
      rw [railA.token _ (by omega), railB.token _ (by omega)] at observed
      rw [ite_eq_left rfl, ite_eq_right (by omega), List.getElem?_eq_getElem greater] at observed
      exact (end_distinct left[right.length] (by simpa using observed)).elim
  change left = right
  apply List.ext_getElem?
  intro i
  by_cases within : i < left.length
  · have inRight : i < right.length := by omega
    have printed := cell_eq equal (anchor w i) 0
    rw [railA.token _ (by omega), railB.token _ (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)] at printed
    have ha : left[i]? = some left[i] := List.getElem?_eq_getElem within
    have hb : right[i]? = some right[i] := List.getElem?_eq_getElem inRight
    rw [ha, hb] at printed ⊢
    cases ta : left[i] with
    | literal n =>
      cases tb : right[i] with
      | literal m =>
        apply congrArg (some ∘ Token.literal)
        have nFits : n < 10 ^ w := literal_fits (ha.trans (congrArg some ta))
        have mFits : m < 10 ^ w := by
          rw [← widths]
          exact literal_fits (hb.trans (congrArg some tb))
        apply eq_of_digits nFits mFits
        intro j hj
        have observed := cell_eq equal (anchor w i + (j : Int)) 2
        have below : (j : Int) < pitch w := by simp [pitch]; omega
        rw [display_literal_cell w i j left n (ha.trans (congrArg some ta)) below,
          display_literal_cell w i j right m (hb.trans (congrArg some tb)) below] at observed
        simpa [hj] using observed
      | operator op =>
        rw [ta, tb] at printed
        cases op <;> simp only [Option.map_some, Option.some.injEq, tokenGlyph, opcode] at printed <;>
          exfalso <;> revert printed <;> decide
    | operator op =>
      cases tb : right[i] with
      | literal m =>
        rw [ta, tb] at printed
        cases op <;> simp only [Option.map_some, Option.some.injEq, tokenGlyph, opcode] at printed <;>
          exfalso <;> revert printed <;> decide
      | operator kind =>
        rw [ta, tb] at printed
        cases op <;> cases kind <;> first
        | rfl
        | simp only [Option.map_some, Option.some.injEq, tokenGlyph, opcode] at printed
          exfalso
          revert printed
          decide
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Grade4.InkExpr
