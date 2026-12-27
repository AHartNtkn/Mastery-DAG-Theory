import InkExprResultFerry
import InkTranslate

/-! The shared addition program on a populated expression worksheet panel. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
local notation "cell" => InkDecimal.read

structure AdditionPanel (board : Board limits) (x : Int) (columns : Columns)
    (carry : Carry) : Prop where
  cursor : board.pos = (x,0)
  left : ∀ i : Nat, cell board (x+(i : Int)) 0 = columns[i]?.map (digitGlyph ∘ Prod.fst)
  right : ∀ i : Nat, cell board (x+(i : Int)) 1 = columns[i]?.map (digitGlyph ∘ Prod.snd)
  carry : cell board x 2 = some (carryGlyph carry)
  scratch : ∀ i < columns.length,
    cell board (x+(i : Int)) 3 = none ∧ cell board (x+(i : Int)) 4 = none ∧
    cell board (x+(i : Int)) (-1) = none ∧ cell board (x+((i+1 : Nat) : Int)) 2 = none

private theorem headReady {board : Board limits} {x : Int} {a b : Digit}
    {tail : Columns} {carry : Carry}
    (ready : AdditionPanel board x ((a,b)::tail) carry) :
    let next := updatedColumn board a b carry
    let total := columnSum (pairSum a b) carry
    AdditionPanel next (x+1) tail (highCarry total) := by
  have shiftIndex (i : Nat) : x+1+(i : Int) = x+((i+1 : Nat) : Int) := by omega
  have first (i : Nat) : x+((i : Int)+1) ≠ x := by omega
  have later (i : Nat) : (1 : Int)+((i : Int)+1) ≠ 1 := by omega
  have plusTwo (i : Nat) : (1 : Int)+((i : Int)+1) = (i : Int)+2 := by omega
  refine ⟨by simp [updatedColumn, write, shift, ready.cursor], ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [read_updated board x _ _ a b carry ready.cursor, shiftIndex]
      using ready.left (i+1)
  · intro i
    simpa [read_updated board x _ _ a b carry ready.cursor, shiftIndex]
      using ready.right (i+1)
  · simp [read_updated board x _ _ a b carry ready.cursor, carryGlyph]
  · intro i hi
    obtain ⟨p,t,d,c⟩ := ready.scratch (i+1) (by simp; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [read_updated board x _ _ a b carry ready.cursor, shiftIndex, first i] using p
    · simpa [read_updated board x _ _ a b carry ready.cursor, shiftIndex, first i] using t
    · simpa [read_updated board x _ _ a b carry ready.cursor, shiftIndex, first i] using d
    · simpa [read_updated board x _ _ a b carry ready.cursor, later i, shiftIndex, Int.add_assoc, plusTwo i, show (i : Int)+2 ≠ 1 by omega] using c

def additionWrites (x : Int) (width : Nat) (site : Site) : Prop :=
  (site.2 = 2 ∧ x < site.1 ∧ site.1 ≤ x+(width : Int)) ∨
  ((site.2 = -1 ∨ site.2 = 3 ∨ site.2 = 4) ∧ x ≤ site.1 ∧ site.1 < x+(width : Int))

theorem additionPanel_runs (board : Board limits) (x : Int) (columns : Columns) (carry : Carry)
    (ready : AdditionPanel board x columns carry) :
    ∃ output actions digits, ∃ terminal : Carry,
      Runs InkDecimal.program board (output,true) actions ∧
      output.pos = (x+(columns.length : Int),0) ∧ digits.length = columns.length ∧
      (∀ (i : Nat), i < digits.length → cell output (x+(i : Int)) (-1) = digits[i]?.map digitGlyph) ∧
      digitValue digits + 10^columns.length * terminal.val =
        inputValue Prod.fst columns + inputValue Prod.snd columns + carry.val ∧
      (∀ site, ¬ additionWrites x columns.length site → output.ink site = board.ink site) := by
  induction columns generalizing board x carry with
  | nil =>
    have off : sees board hasColumn = false := by
      simpa [sees, sample, ready.cursor, shift, InkDecimal.read] using ready.left 0
    obtain ⟨actions, ran⟩ := InkDivide.repeat_stop _ column board off
    refine ⟨board,actions,[],carry,ran,by simpa using ready.cursor,rfl,?_,?_,fun _ _ => rfl⟩
    · simp
    · simp [digitValue, inputValue]
  | cons operands tail ih =>
    obtain ⟨a,b⟩ := operands
    let next := updatedColumn board a b carry
    let total := columnSum (pairSum a b) carry
    have left : cell board x 0 = some (digitGlyph a) := by simpa using ready.left 0
    have right : cell board x 1 = some (digitGlyph b) := by simpa using ready.right 0
    have on : sees board hasColumn = true := by simp [sees, sample, ready.cursor, shift, show board.ink (x,0) = _ from left]
    obtain ⟨scratchPair,scratchTotal,scratchDigit,scratchCarry⟩ := ready.scratch 0 (by simp)
    have enter := column_runs board x a b carry ready.cursor left right ready.carry
      (by simpa using scratchPair) (by simpa using scratchTotal) (by simpa using scratchDigit)
      (by simpa using scratchCarry) 0
    obtain ⟨front, execution⟩ := eval_iff_exists_actions.mp enter
    obtain ⟨output, later, digits, terminal, ranTail, atEnd, width, row, equation, frame⟩ :=
      ih next (x+1) (highCarry total) (headReady ready)
    obtain ⟨actions, ran⟩ := InkDivide.repeat_step _ _ on
      ⟨front, ⟨6, outline column, execution⟩⟩ ⟨later,ranTail⟩
    refine ⟨output,actions,lowDigit total::digits,terminal,ran,?_,by simp [width],?_,?_,?_⟩
    · simp [atEnd]
      omega
    · intro i inside
      cases i with
      | zero =>
        have noWrite : ¬ additionWrites (x+1) tail.length (x,-1) := by
          simp [additionWrites]
          omega
        simpa [next, read_updated board x _ _ a b carry ready.cursor, total] using (show cell output x (-1) = cell next x (-1) from frame (x,-1) noWrite)
      | succ i =>
        have coordinate : x+((i+1 : Nat) : Int) = x+1+(i : Int) := by omega
        simpa only [coordinate, List.getElem?_cons_succ] using row i (by simp at inside; omega)
    · have sumVal : total.val = a.val + b.val + carry.val := rfl
      have quotient : (highCarry total).val = total.val / 10 := rfl
      have remainder : (lowDigit total).val = total.val % 10 := rfl
      simp only [digitValue, inputValue, List.length_cons, Nat.pow_succ, quotient, remainder] at *
      rw [Nat.mul_right_comm (10^tail.length) 10 terminal.val, Nat.mul_comm _ 10]
      omega
    · intro site outside
      obtain ⟨u,v⟩ := site
      have laterSafe : ¬ additionWrites (x+1) tail.length (u,v) := by
        simp only [additionWrites, List.length_cons, Int.natCast_add] at outside ⊢
        omega
      rw [frame _ laterSafe]
      change cell next u v = cell board u v
      simp only [additionWrites, List.length_cons, Int.natCast_add] at outside
      have nextCarry : ¬ (u = x+1 ∧ v = 2) := by omega
      have nextDigit : ¬ (u = x ∧ v = -1) := by omega
      have nextPair : ¬ (u = x ∧ v = 3) := by omega
      have nextTotal : ¬ (u = x ∧ v = 4) := by omega
      simp [next, read_updated board x _ _ a b carry ready.cursor,
        nextCarry, nextDigit, nextPair, nextTotal]

end Grade4.InkExpr
