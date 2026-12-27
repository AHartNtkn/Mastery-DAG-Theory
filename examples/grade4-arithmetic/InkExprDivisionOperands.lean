import InkExprDivideLoad
import InkExprPanelLoad

/-! Gather the divisor and the reversed dividend from live expression operands. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand

def divisorSites (x : Int) : Destination := fun i p =>
  if p = (x+(i : Int),-20) then some (fun _ => digitGlyph 0)
  else if p = (x+(i : Int),-22) then some digitGlyph
  else if p = (x-2-(i : Int),-10) then some (fun _ => digitGlyph 1)
  else none

def dividendSites (x : Int) (width : Nat) : Destination := fun i p =>
  if p = (x-1-(width : Int)+(i : Int),-20) then some digitGlyph else none

theorem divisorSupport {x : Int} {i : Nat} {p : Site} {f : Digit → Glyph limits}
    (visible : divisorSites x i p = some f) :
    p = (x+(i : Int),-20) ∨ p = (x+(i : Int),-22) ∨ p = (x-2-(i : Int),-10) := by
  unfold divisorSites at visible
  split at visible
  · rename_i seed
    exact Or.inl seed
  · split at visible
    · rename_i digit
      exact Or.inr (Or.inl digit)
    · split at visible
      · rename_i guide
        exact Or.inr (Or.inr guide)
      · simp at visible

theorem dividendSupport {x : Int} {width i : Nat} {p : Site} {f : Digit → Glyph limits}
    (visible : dividendSites x width i p = some f) :
    p = (x-1-(width : Int)+(i : Int),-20) := by
  unfold dividendSites at visible
  split at visible <;> simp_all

theorem gatherDivisor_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (earlier : source < pending) (within : pending ≤ tokens.length)
    (fits : (digits.length : Int) < pitch width)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0))
    (before : input.ink (anchor width pending-1,-10) = none ∧
      input.ink (anchor width pending-1,-22) = none)
    (fresh : ∀ i < digits.length, ∀ p f, divisorSites (anchor width pending) i p = some f →
      input.ink p = none) :
    ∃ output actions, Runs (gather depositDivisor) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧
      LoadedPrefix input width source digits (divisorSites (anchor width pending)) digits.length output.ink ∧
      Rail output width tokens ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) := by
  let x := anchor width pending
  have separate (i j : Nat) (p : Site) (f : Digit → Glyph limits)
      (diff : i ≠ j) (member : divisorSites x i p = some f) :
      divisorSites x j p = none := by
    rcases divisorSupport member with rfl | rfl | rfl <;>
      simp [divisorSites, show (i : Int) ≠ (j : Int) by omega]
  have offRail (i : Nat) (p : Site) (f : Digit → Glyph limits)
      (member : divisorSites x i p = some f) : p.2 < -2 ∨ 3 < p.2 := by
    rcases divisorSupport member with rfl | rfl | rfl <;> dsimp <;> omega
  have writeDigit (i : Nat) (inside : i < digits.length) (board : Board limits)
      (pos : board.pos = (x,0)) (state : LoadedPrefix input width source digits (divisorSites x) i board.ink) :
      ∃ output actions, Runs (depositDivisor digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ ∀ p, output.ink p =
          match divisorSites x i p with
          | none => board.ink p
          | some encode => some (encode digits[i]) := by
    have ruler (j : Nat) (hj : j ≤ i) :
        (board.ink (x-2-(j : Int),-10)).isSome = decide (j < i) := by
      rw [state.destination j (by omega) _ (fun _ => digitGlyph 1) (by simp [divisorSites])]
      by_cases previous : j < i <;> simp [previous]
    have divisor (j : Nat) (hj : j ≤ i) :
        (board.ink (x+(j : Int),-22)).isSome = decide (j < i) := by
      rw [state.destination j (by omega) _ digitGlyph (by simp [divisorSites])]
      by_cases previous : j < i <;> simp [previous]
    have edge₁ : board.ink (x-1,-10) = none := by
      rw [state.outside _ (by simp [SourceMarks])
        (fun _ _ => by simp [divisorSites]; omega)]
      exact before.1
    have edge₂ : board.ink (x-1,-22) = none := by
      rw [state.outside _ (by simp [SourceMarks])
        (fun _ _ => by simp [divisorSites]; omega)]
      exact before.2
    have freshRem : board.ink (x+(i : Int),-20) = none := by
      simpa using state.destination i inside _ (fun _ => digitGlyph 0) (by simp [divisorSites])
    obtain ⟨output, actions, ran, stayed, ink⟩ :=
      depositDivisor_runs board x i digits[i] pos ruler edge₁ divisor edge₂ freshRem
    refine ⟨output,actions,ran,stayed.trans pos.symm,?_⟩
    intro p
    rw [ink]
    by_cases seed : p = (x+(i : Int),-20) <;>
      by_cases digit : p = (x+(i : Int),-22) <;>
      by_cases guide : p = (x-2-(i : Int),-10) <;> simp [divisorSites, seed, digit, guide]
  exact gatherPanel_runs earlier within fits (divisorSites x) depositDivisor separate offRail
    writeDigit ready cursor fresh

theorem gatherDividend_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (earlier : source < pending) (within : pending ≤ tokens.length)
    (fits : (digits.length : Int) < pitch width) (length : digits.length = width)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0))
    (ruler : ∀ i ≤ width, (input.ink (anchor width pending-2-(i : Int),-10)).isSome = decide (i < width))
    (rulerEdge : input.ink (anchor width pending-1,-10) = none)
    (fresh : ∀ i < digits.length, ∀ p f, dividendSites (anchor width pending) width i p = some f →
      input.ink p = none) :
    ∃ output actions, Runs (gather depositDividend) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧
      LoadedPrefix input width source digits (dividendSites (anchor width pending) width) digits.length output.ink ∧
      Rail output width tokens ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) := by
  let x := anchor width pending
  have separate (i j : Nat) (p : Site) (f : Digit → Glyph limits)
      (diff : i ≠ j) (member : dividendSites x width i p = some f) :
      dividendSites x width j p = none := by
    have eq := dividendSupport member
    subst p
    simp [dividendSites, show (i : Int) ≠ (j : Int) by omega]
  have offRail (i : Nat) (p : Site) (f : Digit → Glyph limits)
      (member : dividendSites x width i p = some f) : p.2 < -2 ∨ 3 < p.2 := by
    rw [dividendSupport member]
    dsimp
    omega
  have writeDigit (i : Nat) (inside : i < digits.length) (board : Board limits)
      (pos : board.pos = (x,0)) (state : LoadedPrefix input width source digits (dividendSites x width) i board.ink) :
      ∃ output actions, Runs (depositDividend digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ ∀ p, output.ink p =
          match dividendSites x width i p with
          | none => board.ink p
          | some encode => some (encode digits[i]) := by
    have guide (j : Nat) (hj : j ≤ width) :
        (board.ink (x-2-(j : Int),-10)).isSome = decide (j < width) := by
      rw [state.outside _ (by simp [SourceMarks]) (fun _ _ => by simp [dividendSites])]
      exact ruler j hj
    have edge : board.ink (x-1,-10) = none := by
      rw [state.outside _ (by simp [SourceMarks]) (fun _ _ => by simp [dividendSites])]
      exact rulerEdge
    have prefixRow (j : Nat) (hj : j ≤ i) :
        (board.ink (x-1-(width : Int)+(j : Int),-20)).isSome = decide (j < i) := by
      rw [state.destination j (by omega) _ digitGlyph (by simp [dividendSites])]
      by_cases previous : j < i <;> simp [previous]
    obtain ⟨output, actions, ran, stayed, ink⟩ :=
      depositDividend_runs board x width i digits[i] (by omega) pos guide edge prefixRow
    refine ⟨output,actions,ran,stayed.trans pos.symm,?_⟩
    intro p
    rw [ink]
    by_cases digit : p = (x-1-(width : Int)+(i : Int),-20) <;> simp [dividendSites, digit]
  exact gatherPanel_runs earlier within fits (dividendSites x width) depositDividend separate offRail
    writeDigit ready cursor fresh

end Grade4.InkExpr
