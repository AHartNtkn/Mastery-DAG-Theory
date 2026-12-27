import InkExprHorizontal

/-! Physically gather a live stack operand into the horizontal arithmetic panel. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand

def gatheredSites (width source : Nat) (digits : List Digit) (x y : Int) (site : Site) : Prop :=
  site = (anchor width source,-2) ∨
  (site.2 = 3 ∧ anchor width source ≤ site.1 ∧ site.1 < anchor width source+(digits.length : Int)) ∨
  (site.2 = y ∧ x ≤ site.1 ∧ site.1 < x+(digits.length : Int))

theorem gatherAddend_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (sourceBefore : source < pending) (pendingBound : pending ≤ tokens.length)
    (widthBound : (digits.length : Int) < pitch width)
    (left subtract : Bool)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0))
    (empty : ∀ i ≤ digits.length, input.ink (anchor width pending+(i : Int), addendHeight left subtract) = none)
    (boundary : input.ink (anchor width pending-1, addendHeight left subtract) = none) :
    ∃ output actions, Runs (gather (depositAddend left subtract)) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧
      (∀ (i : Nat), i ≤ digits.length →
        output.ink (anchor width pending+(i : Int),addendHeight left subtract) = digits[i]?.map digitGlyph) ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) ∧
      (∀ site, ¬ gatheredSites width source digits (anchor width pending)
        (addendHeight left subtract) site → output.ink site = input.ink site) := by
  let x := anchor width pending
  let y := addendHeight left subtract
  have high : 3 < y := by cases left <;> cases subtract <;> decide
  let placed (n : Nat) (ink : Site → Option (Glyph limits)) :=
    (∀ i ≤ digits.length, ink (x+(i : Int),y) =
      if i < n then digits[i]?.map digitGlyph else none) ∧
    (∀ site, ¬ gatheredSites width source digits x y site → ink site = input.ink site)
  have placedMark (board : Board limits) (i : Nat) (inside : i < digits.length)
      (pos : board.pos = (anchor width source+(i : Int),2))
      (loaded : placed i board.ink) :
      placed i (write board progressPort (digitGlyph 1)).ink := by
    refine ⟨?_, ?_⟩
    · intro j hj
      have different : (x+(j : Int),y) ≠ (anchor width source+(i : Int),3) := by
        intro eq
        have bad := congrArg Prod.snd eq
        dsimp at bad
        omega
      simp [write, pos, shift, different, loaded.1 j hj]
    · intro site outside
      have off : site ≠ (anchor width source+(i : Int),3) := by
        intro eq
        subst site
        exact outside (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
      simp [write, pos, shift, off, loaded.2 site outside]
  have placedRetire (board : Board limits) (pos : board.pos = (anchor width source,0))
      (loaded : placed digits.length board.ink) :
      placed digits.length (write board poppedPort (digitGlyph 1)).ink := by
    refine ⟨?_, ?_⟩
    · intro j hj
      simp [write, pos, shift, loaded.1 j hj, show y ≠ -2 by omega]
    · intro site outside
      have off : site ≠ (anchor width source,-2) := fun eq => outside (Or.inl eq)
      simp [write, pos, shift, off, loaded.2 site outside]
  have deposits (i : Nat) (inside : i < digits.length) (board : Board limits)
      (pos : board.pos = (x,0)) (loaded : placed i board.ink) :
      ∃ output actions, Runs (depositAddend left subtract digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ placed (i+1) output.ink ∧
        ∀ site : Site, -2 ≤ site.2 → site.2 ≤ 3 → output.ink site = board.ink site := by
    have outside : ¬ gatheredSites width source digits x y (x-1,y) := by
      rintro (atPops | atProgress | atOperand)
      · have eq := congrArg Prod.snd atPops
        dsimp at eq
        omega
      · dsimp at atProgress
        omega
      · dsimp at atOperand
        omega
    have prev : board.ink (x-1,y) = none :=
      (loaded.2 _ outside).trans boundary
    have filled (k : Nat) (hk : k ≤ i) :
        (board.ink (x+(k : Int),y)).isSome = decide (k < i) := by
      rw [loaded.1 k (by omega)]
      by_cases before : k < i
      · simp [before, List.getElem?_eq_getElem (show k < digits.length by omega)]
      · simp [before]
    obtain ⟨output, actions, ran, stayed, writeAt⟩ :=
      depositAddend_runs board x left subtract digits[i] i pos filled prev
    refine ⟨output,actions,ran,stayed.trans pos.symm,⟨?_,?_⟩,?_⟩
    · intro k hk
      rw [writeAt]
      by_cases atWrite : k = i
      · subst k
        simp [y, List.getElem?_eq_getElem inside]
      · have different : (k : Int) ≠ (i : Int) := by omega
        have before : k < i+1 ↔ k < i := by omega
        simp [y, different, before, loaded.1 k hk]
    · intro site safe
      have off : site ≠ (x+(i : Int),y) := by
        intro eq
        subst site
        exact safe (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))
      rw [writeAt, ite_eq_right off]
      exact loaded.2 site safe
    · intro site _ upper
      have off : site ≠ (x+(i : Int),y) := by
        intro eq
        have atRow := congrArg Prod.snd eq
        dsimp at atRow
        omega
      rw [writeAt, ite_eq_right off]
  obtain ⟨output, actions, ran, atEnd, completed, _, popped⟩ :=
    gather_runs sourceBefore pendingBound widthBound (depositAddend left subtract) placed
      placedMark placedRetire deposits ready cursor (by exact ⟨fun i hi => by simpa using empty i hi, fun _ _ => rfl⟩)
  refine ⟨output,actions,ran,atEnd,?_,popped,completed.2⟩
  intro i hi
  by_cases inside : i < digits.length
  · simpa [inside, x, y] using completed.1 i hi
  · simpa [inside, x, y] using completed.1 i hi

end Grade4.InkExpr
