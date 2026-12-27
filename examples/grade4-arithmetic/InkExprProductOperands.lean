import InkExprProductLoad
import InkExprPanelLoad

/-! Gather the two product operands through the same source-stack ferry. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand InkMultiply

def multiplierSites (x : Int) : Destination := fun i p =>
  if p = (x,23+height i) ∨ p = (x,18+height i) then some (fun _ => digitGlyph 0)
  else if p = (x,20+height i) then some digitGlyph else none

def multiplicandSites (x : Int) : Destination := fun i p =>
  if p = (x+2*(i : Int),17) then some (fun _ => digitGlyph 0)
  else if p = (x+2*(i : Int),16) then some digitGlyph else none

theorem multiplierSupport {x : Int} {i : Nat} {p : Site} {f : Digit → Glyph limits}
    (member : multiplierSites x i p = some f) :
    p = (x,23+height i) ∨ p = (x,18+height i) ∨ p = (x,20+height i) := by
  unfold multiplierSites at member
  split at member
  · rename_i selected
    exact selected.elim Or.inl (fun atCarry => Or.inr (Or.inl atCarry))
  · split at member
    · rename_i header
      exact Or.inr (Or.inr header)
    · simp at member

theorem multiplicandSupport {x : Int} {i : Nat} {p : Site} {f : Digit → Glyph limits}
    (member : multiplicandSites x i p = some f) :
    p = (x+2*(i : Int),17) ∨ p = (x+2*(i : Int),16) := by
  unfold multiplicandSites at member
  split at member
  · rename_i seed
    exact Or.inl seed
  · split at member
    · rename_i digit
      exact Or.inr digit
    · simp at member

theorem gatherMultiplier_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (earlier : source < pending) (within : pending ≤ tokens.length)
    (fits : (digits.length : Int) < pitch width)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0))
    (before : input.ink (anchor width pending,13) = none)
    (fresh : ∀ i < digits.length, ∀ p f, multiplierSites (anchor width pending) i p = some f →
      input.ink p = none) :
    ∃ output actions, Runs (gather depositMultiplier) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧
      LoadedPrefix input width source digits (multiplierSites (anchor width pending)) digits.length output.ink ∧
      Rail output width tokens ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) := by
  let x := anchor width pending
  have separate (i j : Nat) (p : Site) (f : Digit → Glyph limits)
      (diff : i ≠ j) (member : multiplierSites x i p = some f) :
      multiplierSites x j p = none := by
    have disjoint (k : Int) (choices : k = 18 ∨ k = 20 ∨ k = 23) : p ≠ (x,k+height j) := by
      intro eq
      have supports := multiplierSupport member
      rcases supports with old | old | old <;>
        have same := congrArg Prod.snd (old.symm.trans eq) <;> dsimp [height] at same <;> omega
    simp [multiplierSites, disjoint 23 (by decide), disjoint 18 (by decide), disjoint 20 (by decide)]
  have outOfRail (i : Nat) (p : Site) (f : Digit → Glyph limits)
      (member : multiplierSites x i p = some f) : p.2 < -2 ∨ 3 < p.2 := by
    rcases multiplierSupport member with rfl | rfl | rfl <;> dsimp [height] <;> omega
  have localRuns (i : Nat) (inside : i < digits.length) (board : Board limits)
      (pos : board.pos = (x,0)) (state : LoadedPrefix input width source digits (multiplierSites x) i board.ink) :
      ∃ output actions, Runs (depositMultiplier digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ ∀ p, output.ink p =
          match multiplierSites x i p with
          | none => board.ink p
          | some encode => some (encode digits[i]) := by
    have headerSite (j : Nat) : multiplierSites x j (x,20+height j) = some digitGlyph := by
      simp [multiplierSites] <;> omega
    have carrySite : multiplierSites x i (x,18+height i) = some (fun _ => digitGlyph 0) := by
      simp [multiplierSites]
    have shiftSite : multiplierSites x i (x,23+height i) = some (fun _ => digitGlyph 0) := by
      simp [multiplierSites]
    have prefixColumn (j : Nat) (hj : j ≤ i) :
        (board.ink (x,20+height j)).isSome = decide (j < i) := by
      rw [state.destination j (by omega) _ _ (headerSite j)]
      by_cases more : j < i <;> simp [more]
    have clearLow : board.ink (x,13) = none := by
      have noSite (j : Nat) : multiplierSites x j (x,13) = none := by
        have h₁ : (13 : Int) ≠ 23+height j := by unfold height; omega
        have h₂ : (13 : Int) ≠ 18+height j := by unfold height; omega
        have h₃ : (13 : Int) ≠ 20+height j := by unfold height; omega
        simp [multiplierSites, h₁, h₂, h₃]
      rw [state.outside _ (by simp [SourceMarks]) (fun j _ => noSite j)]
      exact before
    have carryBlank : board.ink (x,18+height i) = none := by
      simpa using state.destination i inside _ _ carrySite
    have shiftBlank : board.ink (x,23+height i) = none := by
      simpa using state.destination i inside _ _ shiftSite
    obtain ⟨output, actions, ran, back, ink⟩ :=
      depositMultiplier_runs board x i digits[i] pos prefixColumn clearLow carryBlank shiftBlank
    refine ⟨output,actions,ran,back.trans pos.symm,fun p => ?_⟩
    rw [ink]
    by_cases shift : p = (x,23+height i) <;> by_cases carry : p = (x,18+height i) <;>
      by_cases head : p = (x,20+height i) <;> simp [multiplierSites, shift, carry, head]
  exact gatherPanel_runs earlier within fits (multiplierSites x) depositMultiplier separate outOfRail
    localRuns ready cursor fresh

theorem gatherMultiplicand_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (earlier : source < pending) (within : pending ≤ tokens.length)
    (fits : (digits.length : Int) < pitch width)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0))
    (before : input.ink (anchor width pending-2,16) = none)
    (fresh : ∀ i < digits.length, ∀ p f, multiplicandSites (anchor width pending) i p = some f →
      input.ink p = none) :
    ∃ output actions, Runs (gather depositMultiplicand) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧
      LoadedPrefix input width source digits (multiplicandSites (anchor width pending)) digits.length output.ink ∧
      Rail output width tokens ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) := by
  let x := anchor width pending
  have separate (i j : Nat) (p : Site) (f : Digit → Glyph limits)
      (diff : i ≠ j) (member : multiplicandSites x i p = some f) :
      multiplicandSites x j p = none := by
    rcases multiplicandSupport member with rfl | rfl <;>
      simp [multiplicandSites, show 2*(i : Int) ≠ 2*(j : Int) by omega]
  have outOfRail (i : Nat) (p : Site) (f : Digit → Glyph limits)
      (member : multiplicandSites x i p = some f) : p.2 < -2 ∨ 3 < p.2 := by
    rcases multiplicandSupport member with rfl | rfl <;> dsimp <;> omega
  have localRuns (i : Nat) (inside : i < digits.length) (board : Board limits)
      (pos : board.pos = (x,0)) (state : LoadedPrefix input width source digits (multiplicandSites x) i board.ink) :
      ∃ output actions, Runs (depositMultiplicand digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ ∀ p, output.ink p =
          match multiplicandSites x i p with
          | none => board.ink p
          | some encode => some (encode digits[i]) := by
    have digitSite (j : Nat) : multiplicandSites x j (x+2*(j : Int),16) = some digitGlyph := by
      simp [multiplicandSites]
    have accSite : multiplicandSites x i (x+2*(i : Int),17) = some (fun _ => digitGlyph 0) := by
      simp [multiplicandSites]
    have prefixRow (j : Nat) (hj : j ≤ i) :
        (board.ink (x+2*(j : Int),16)).isSome = decide (j < i) := by
      rw [state.destination j (by omega) _ _ (digitSite j)]
      by_cases more : j < i <;> simp [more]
    have clearLeft : board.ink (x-2,16) = none := by
      rw [state.outside _ (by simp [SourceMarks]) (fun j _ => by simp [multiplicandSites]; omega)]
      exact before
    have accBlank : board.ink (x+2*(i : Int),17) = none := by
      simpa using state.destination i inside _ _ accSite
    obtain ⟨output, actions, ran, back, ink⟩ :=
      depositMultiplicand_runs board x i digits[i] pos prefixRow clearLeft accBlank
    refine ⟨output,actions,ran,back.trans pos.symm,fun p => ?_⟩
    rw [ink]
    by_cases seed : p = (x+2*(i : Int),17) <;>
      by_cases digit : p = (x+2*(i : Int),16) <;> simp [multiplicandSites, seed, digit]
  exact gatherPanel_runs earlier within fits (multiplicandSites x) depositMultiplicand separate outOfRail
    localRuns ready cursor fresh

end Grade4.InkExpr
