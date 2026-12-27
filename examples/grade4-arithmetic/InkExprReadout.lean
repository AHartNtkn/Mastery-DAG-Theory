import InkExprControl

/-! A returned expression value is decoded from its written decimal row. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink InkDecimal InkBand

theorem readBackward_row (board : Board limits) (x : Int) (digits : List Digit)
    (acc fuel : Nat) (sufficient : digits.length < fuel)
    (row : ∀ i ≤ digits.length, board.ink (x-(i : Int),2) = digits[i]?.map digitGlyph) :
    readBackward board x acc fuel = some (digits.foldl (fun value d => 10*value+d.val) acc) := by
  induction digits generalizing x acc fuel with
  | nil =>
    cases fuel with
    | zero => simp at sufficient
    | succ fuel =>
      have blank : board.ink (x,2) = none := by simpa using row 0 (by simp)
      simp [readBackward, blank]
  | cons d digits ih =>
    cases fuel with
    | zero => simp at sufficient
    | succ fuel =>
      have first : board.ink (x,2) = some (digitGlyph d) := by
        simpa using row 0 (by simp)
      have tail (i : Nat) (inside : i ≤ digits.length) :
          board.ink (x-1-(i : Int),2) = digits[i]?.map digitGlyph := by
        have same : x-1-(i : Int) = x-((i+1 : Nat) : Int) := by omega
        simpa only [same, List.getElem?_cons_succ] using row (i+1) (by simp; omega)
      have small : (digitGlyph d).val < 10 := d.isLt
      simpa [readBackward, first, small, digitGlyph, glyph] using
        ih (x-1) (10*acc+d.val) fuel (by simp at sufficient; omega) tail

theorem readout_row (board : Board limits) (x : Int) (digits : List Digit)
    (cursor : board.pos = (x+1,2)) (nonempty : digits ≠ [])
    (sufficient : digits.length ≤ (x+1).toNat) (after : board.ink (x+1,2) = none)
    (row : ∀ i ≤ digits.length, board.ink (x-(i : Int),2) = digits[i]?.map digitGlyph) :
    readout board = some (digits.foldl (fun value d => 10*value+d.val) 0) := by
  have first : (board.ink (x,2)).isSome = true := by
    have visible := row 0 (Nat.zero_le _)
    cases digits with
    | nil => exact False.elim (nonempty rfl)
    | cons d ds => simp at visible; simp [visible]
  have start : x+1-1 = x := by omega
  simp only [readout, cursor, after, first, start, guard, bind, Option.bind, pure,
    ite_true]
  exact readBackward_row board x digits 0 ((x+1).toNat+1) (by omega) row

end Grade4.InkExpr
