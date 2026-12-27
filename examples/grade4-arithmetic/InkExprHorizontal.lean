import InkExprAdditionPanel
import InkExprDigits

/-! Execute the shared addition or subtraction kernel on a filled expression panel. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkTranslate (translate)
open InkGcd (seq scan)
open InkDivide (walkBy south)

structure HorizontalPanel (board : Board limits) (x : Int) (columns : Columns)
    (subtract : Bool) : Prop where
  cursor : board.pos = (x,20)
  left : ∀ i : Nat, board.ink (x+(i : Int),20) = columns[i]?.map (digitGlyph ∘ Prod.fst)
  right : ∀ i : Nat, board.ink (x+(i : Int),addendHeight false subtract) =
    columns[i]?.map (digitGlyph ∘ Prod.snd)
  scratch : ∀ i : Nat, ∀ y : Int, y = 19 ∨ y = 22 ∨ y = 23 ∨ y = 24 ∨ (subtract ∧ y = 21) →
    board.ink (x+(i : Int),y) = none

theorem horizontalKernel_runs (board : Board limits) (x : Int) (cols : Columns)
    (subtract : Bool) (ready : HorizontalPanel board x cols subtract)
    (valid : if subtract then inputValue Prod.snd cols ≤ inputValue Prod.fst cols
      else inputValue Prod.fst cols + inputValue Prod.snd cols < 10^cols.length) :
    ∃ output actions digits,
      Runs (horizontalKernel subtract) board (output,true) actions ∧
      output.pos = (x+(cols.length : Int),20) ∧ digits.length = cols.length ∧
      (∀ (i : Nat), i ≤ digits.length →
        output.ink (x+(i : Int),19) = digits[i]?.map digitGlyph) ∧
      digitValue digits = (if subtract then inputValue Prod.fst cols - inputValue Prod.snd cols
        else inputValue Prod.fst cols + inputValue Prod.snd cols) ∧
      (∀ u v : Int, v < 19 ∨ 24 < v ∨ u < x ∨ x+(cols.length : Int) < u →
        output.ink (u,v) = board.ink (u,v)) := by
  let base := translate 0 (-20) board
  have basePos : base.pos = (x,0) := by simp [base, translate, ready.cursor]
  have lift_in : translate 0 20 base = board := InkTranslate.translate_inverse _ _ _
  cases subtract with
  | false =>
    have blank : sample base (offset 0 2) = none := by
      simp only [sample, basePos, shift]
      simpa [base, translate] using ready.scratch 0 22 (by decide)
    obtain ⟨head, seeded⟩ := InkReduction.stampAt_runs base (offset 0 2) 0 blank
    let seed := write base (offset 0 2) (digitGlyph 0)
    have seedInk (u v : Int) (other : (u,v) ≠ (x,2)) :
        seed.ink (u,v) = board.ink (u,v+20) := by
      simp only [seed, write, shift, basePos, Int.add_zero, Int.zero_add]
      rw [ite_eq_right other]
      simp [base, translate]
    have pad : AdditionPanel seed x cols 0 := by
      refine ⟨basePos, ?_, ?_, ?_, ?_⟩
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.left i)
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.right i)
      · simp [InkDecimal.read, seed, write, shift, basePos, digitGlyph, carryGlyph, glyph]
      · intro i _
        simp only [InkDecimal.read]
        rw [seedInk _ _ (by intro eq; injection eq; omega), seedInk _ _ (by intro eq; injection eq; omega),
          seedInk _ _ (by intro eq; injection eq; omega), seedInk _ _ (by intro eq; injection eq; omega)]
        exact ⟨ready.scratch i 23 (by decide), ready.scratch i 24 (by decide),
          ready.scratch i 19 (by decide), ready.scratch (i+1) 22 (by decide)⟩
    obtain ⟨flat, tail, digits, carry, ran, cursor, length, row, arithmetic, preserved⟩ :=
      additionPanel_runs seed x cols 0 pad
    obtain ⟨slab, computed⟩ := runs_then ⟨head,seeded⟩ ⟨tail,ran⟩
    let output := translate 0 20 flat
    have transported := InkTranslate.translate_runs_exact 0 20 computed
    rw [lift_in] at transported
    refine ⟨output,slab,digits,transported,by simp [output, translate, cursor],length,?_,?_,?_⟩
    · intro i hi
      by_cases inside : i < digits.length
      · simpa [output, translate, InkDecimal.read] using row i inside
      · have endpoint : i = cols.length := by omega
        have empty : digits[i]? = none := List.getElem?_eq_none (by omega)
        have unaffected : ¬ additionWrites x cols.length (x+(i : Int),-1) := by
          simp only [additionWrites, endpoint]
          omega
        have cell : flat.ink (x+(i : Int),-1) = board.ink (x+(i : Int),19) :=
          (preserved _ unaffected).trans (seedInk _ _ (by intro eq; injection eq; omega))
        simpa [output, translate, empty, cell] using ready.scratch i 19 (by decide)
    · have c : (0 : Carry).val = 0 := rfl
      have bound : inputValue Prod.fst cols + inputValue Prod.snd cols < 10^cols.length := valid
      have carryZero : carry.val = 0 := by
        by_cases zero : carry.val = 0
        · exact zero
        · have one : carry.val = 1 := by have small := carry.isLt; omega
          rw [one, Nat.mul_one, c] at arithmetic
          omega
      simpa [carryZero, c] using arithmetic
    · intro u v outside
      have safe : ¬ additionWrites x cols.length (u,v-20) := by
        simp only [additionWrites]
        omega
      have notSeed : (u,v-20) ≠ (x,2) := by intro p; injection p; omega
      have effect := (preserved _ safe).trans (seedInk u (v-20) notSeed)
      simpa [output, translate] using effect
  | true =>
    have blank : InkDecimal.read base x 2 = none := by
      simpa [InkDecimal.read, base, translate] using ready.scratch 0 22 (by decide)
    let seed := write base (offset 0 2) (carryGlyph 1)
    have seedInk (u v : Int) (other : (u,v) ≠ (x,2)) :
        seed.ink (u,v) = board.ink (u,v+20) := by
      simp only [seed, write, shift, basePos, Int.add_zero, Int.zero_add]
      rw [ite_eq_right other]
      simp [base, translate]
    have pad : InkSubtract.Unseeded base x cols := by
      refine ⟨blank, ⟨basePos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.left i)
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.right i)
      · simp [InkDecimal.read, write, shift, basePos]
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.scratch (i+1) 22 (by decide))
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.scratch i 21 (by decide))
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.scratch i 23 (by decide))
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.scratch i 24 (by decide))
      · intro i
        exact (seedInk _ _ (by intro eq; injection eq; omega)).trans (ready.scratch i 19 (by decide))
    obtain ⟨flat, trace, digits, carry, ran, cursor, length, row, _, arithmetic, preserved⟩ :=
      InkSubtract.program_runs cols base x pad
    obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
    let output := translate 0 20 flat
    have transported := InkTranslate.translate_runs_exact 0 20
      (show Runs InkSubtract.program base (flat,true) actions from ⟨_,trace,labelled⟩)
    rw [lift_in] at transported
    have span := InkSubtract.digitValue_lt digits
    rw [length] at span
    have greater : inputValue Prod.snd cols ≤ inputValue Prod.fst cols := valid
    have carryOne : carry.val = 1 := by
      have small := carry.isLt
      by_cases one : carry.val = 1
      · exact one
      · have zero : carry.val = 0 := by omega
        simp [zero] at arithmetic
        omega
    refine ⟨output,actions,digits,transported,by simp [output, translate, cursor],length,?_,?_,?_⟩
    · intro i _
      simpa [output, translate, InkDecimal.read] using row i
    · simp [carryOne] at arithmetic
      simp
      omega
    · intro u v outside
      have first : (u,v-20) ≠ (x,2) := by intro p; injection p; omega
      have other : ¬ InkSubtract.SweepWrites x cols.length u (v-20) := by
        unfold InkSubtract.SweepWrites
        omega
      simpa [output, translate, base, InkDecimal.read] using preserved u (v-20) first other

theorem horizontalResult_runs (board : Board limits) (width token : Nat)
    (tokens : List Token) (cols : Columns) (subtract : Bool)
    (ready : HorizontalPanel board (anchor width token) cols subtract)
    (rail : Rail board width tokens) (within : token < tokens.length)
    (fits : (cols.length : Int) < pitch width)
    (valid : if subtract then inputValue Prod.snd cols ≤ inputValue Prod.fst cols
      else inputValue Prod.fst cols + inputValue Prod.snd cols < 10^cols.length)
    (before : board.ink (anchor width token-1,19) = none)
    (clean : ∀ i ≤ cols.length,
      board.ink (anchor width token+(i : Int),17) = none ∧
      board.ink (anchor width token+(i : Int),2) = none) :
    ∃ output actions digits,
      Runs (append (horizontalKernel subtract) recoverSum) board (output,true) actions ∧
      output.pos = (anchor width token,0) ∧ digits.length = cols.length ∧
      (∀ (i : Nat), i ≤ digits.length → output.ink (anchor width token+(i : Int),2) = digits[i]?.map digitGlyph) ∧
      digitValue digits = (if subtract then inputValue Prod.fst cols - inputValue Prod.snd cols
        else inputValue Prod.fst cols + inputValue Prod.snd cols) ∧
      (∀ p : Site, (p.2 ≠ 17 ∧ p.2 ≠ 2 ∧ (p.2 < 19 ∨ 24 < p.2)) ∨
        p.1 < anchor width token ∨ anchor width token+(cols.length : Int) < p.1 →
        output.ink p = board.ink p) := by
  let x := anchor width token
  obtain ⟨kernel, front, digits, computed, next, length, row, value, frame⟩ :=
    horizontalKernel_runs board x cols subtract ready valid
  have refRail : Rail kernel width tokens :=
    rail.congr (fun u => frame u 0 (Or.inl (by omega)))
  have scratch : SumResult kernel x digits 0 := by
    refine ⟨row, ?_, ?_, ?_⟩
    · rw [frame (x-1) 19 (Or.inr (Or.inr (Or.inl (by omega))))]
      exact before
    · intro i hi
      rw [frame _ 17 (Or.inl (by omega)), (clean i (by omega)).1]
      simp
    · intro i hi
      rw [frame _ 2 (Or.inl (by omega)), (clean i (by omega)).2]
      simp
  obtain ⟨output, tail, recovered, atEnd, written, retained⟩ :=
    recoverSum_runs kernel width token tokens digits refRail within (by rwa [length])
      (by rwa [length]) scratch
  obtain ⟨actions, ran⟩ := runs_then ⟨front,computed⟩ ⟨tail,recovered⟩
  refine ⟨output,actions,digits,ran,atEnd,length,written,value,?_⟩
  intro p outside
  obtain ⟨u,v⟩ := p
  rw [retained (u,v) (by dsimp at outside ⊢; omega)]
  exact frame u v (by dsimp at outside; omega)

end Grade4.InkExpr
