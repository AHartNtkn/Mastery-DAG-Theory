import InkExprFerryProof

/-! Compose charged operand ferrying with independent panel digit writes. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand

/-- The destination locations and the digit each location receives. -/
abbrev Destination := Nat → Site → Option (Digit → Glyph limits)

def SourceMarks (width source count : Nat) (p : Site) : Prop :=
  p = (anchor width source,-2) ∨
    (p.2 = 3 ∧ anchor width source ≤ p.1 ∧ p.1 < anchor width source+(count : Int))

/-- Each index has permanent cells, and progress marks are made only at the source.
A destination lemma must establish what its actual charged run writes. -/
structure LoadedPrefix (input : Board limits) (width source : Nat) (digits : List Digit)
    (sites : Destination) (count : Nat) (ink : Site → Option (Glyph limits)) : Prop where
  destination : ∀ i (hi : i < digits.length) p encode, sites i p = some encode →
    ink p = if i < count then some (encode digits[i]) else none
  outside : ∀ p, ¬ SourceMarks width source digits.length p →
    (∀ i < digits.length, sites i p = none) → ink p = input.ink p

theorem gatherPanel_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (earlier : source < pending) (within : pending ≤ tokens.length)
    (fits : (digits.length : Int) < pitch width)
    (sites : Destination) (deposit : Digit → Code limits)
    (separate : ∀ i j p encode, i ≠ j → sites i p = some encode → sites j p = none)
    (outOfRail : ∀ i p encode, sites i p = some encode → p.2 < -2 ∨ 3 < p.2)
    (depositRuns : ∀ i (inside : i < digits.length) (board : Board limits),
      board.pos = (anchor width pending,0) → LoadedPrefix input width source digits sites i board.ink →
      ∃ output actions, Runs (deposit digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ ∀ p, output.ink p =
          match sites i p with
          | none => board.ink p
          | some encode => some (encode digits[i]))
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0))
    (fresh : ∀ i < digits.length, ∀ p encode, sites i p = some encode → input.ink p = none) :
    ∃ output actions, Runs (gather deposit) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧ LoadedPrefix input width source digits sites digits.length output.ink ∧
      Rail output width tokens ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) := by
  let loaded := LoadedPrefix input width source digits sites
  have respects (board : Board limits) (period : Nat) (port : Offset limits) (digit : Digit)
      (address : SourceMarks width source digits.length (shift board.pos port.val))
      (near : -2 ≤ (shift board.pos port.val).2 ∧ (shift board.pos port.val).2 ≤ 3)
      (state : loaded period board.ink) : loaded period (write board port (digitGlyph digit)).ink := by
    constructor
    · intro i hi p encode member
      have distant := outOfRail i p encode member
      have off : p ≠ shift board.pos port.val := by
        intro eq
        subst p
        omega
      simp [write, off, state.destination i hi p encode member]
    · intro p off clean
      have different : p ≠ shift board.pos port.val := by intro eq; exact off (eq ▸ address)
      simp [write, different, state.outside p off clean]
  have marks (board : Board limits) (i : Nat) (hi : i < digits.length)
      (pose : board.pos = (anchor width source+(i : Int),2))
      (state : loaded i board.ink) : loaded i (write board progressPort (digitGlyph 1)).ink := by
    apply respects board i progressPort 1 _ _ state
    · exact Or.inr ⟨by simp [pose, shift], by simp [pose, shift]; omega, by simp [pose, shift]; omega⟩
    · simp [pose, shift]
  have retire (board : Board limits) (pose : board.pos = (anchor width source,0))
      (state : loaded digits.length board.ink) : loaded digits.length (write board poppedPort (digitGlyph 1)).ink := by
    apply respects board digits.length poppedPort 1 _ _ state
    · exact Or.inl (by simp [pose, shift])
    · simp [pose, shift]
  have deposits (i : Nat) (inside : i < digits.length) (board : Board limits)
      (pos : board.pos = (anchor width pending,0)) (state : loaded i board.ink) :
      ∃ output actions, Runs (deposit digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ loaded (i+1) output.ink ∧
        ∀ p : Site, -2 ≤ p.2 → p.2 ≤ 3 → output.ink p = board.ink p := by
    obtain ⟨output, actions, ran, posOut, ink⟩ := depositRuns i inside board pos state
    refine ⟨output,actions,ran,posOut,⟨?_,?_⟩,?_⟩
    · intro j jInside p encode member
      rw [ink]
      by_cases same : j = i
      · subst j
        simp [member]
      · have sameOrder : j < i+1 ↔ j < i := by omega
        rw [separate j i p encode same member]
        simpa [sameOrder] using state.destination j jInside p encode member
    · intro p outside clean
      rw [ink, clean i inside]
      exact state.outside p outside clean
    · intro p lo hi
      rw [ink]
      cases present : sites i p with
      | none => rfl
      | some encode => have distant := outOfRail i p encode present; omega
  exact gather_runs earlier within fits deposit loaded marks retire deposits ready cursor
    ⟨fun i hi p encode member => by simpa using fresh i hi p encode member, fun _ _ _ => rfl⟩

end Grade4.InkExpr
