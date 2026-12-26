import InkGcdCorrect
import InkDividePreparation

/-! Studying the Euclidean program with and without the complete division program. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Grade4.InkGcd
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (derives_cold)

private abbrev zeroDigit : Sensor limits := .isGlyph (offset 0 (-2)) (digitGlyph 0)
private abbrev nonblankDigit : Sensor limits := .occupied (offset 0 (-2))
private abbrev previousDivisorDigit : Sensor limits := .occupied (offset (-1) (-2))

private abbrev afterScan (board : Board limits) : Prop :=
  SweepHead (Completed program) zeroDigit (.move east .stop) board ∧ sees board zeroDigit = false

private abbrev insideLoop (board : Board limits) : Prop :=
  SweepHead afterScan nonblankDigit iteration board ∧ sees board nonblankDigit = true

private abbrev afterRewind (board : Board limits) : Prop :=
  SweepHead insideLoop previousDivisorDigit (.move west .stop) board ∧
    sees board previousDivisorDigit = false

private theorem reachesDivision : ∃ board, afterRewind board := by
  obtain ⟨out, acts, ran, _, _⟩ := displayOperands_runs 1 1
  have completed : Completed program (displayOperands 1 1) := ⟨(out,true), acts, ran⟩
  have scanned : afterScan (displayOperands 1 1) := ⟨.entry completed, by decide +kernel⟩
  have entered : insideLoop (displayOperands 1 1) := ⟨.entry scanned, by decide +kernel⟩
  exact ⟨_, .entry entered, by decide +kernel⟩

theorem gcd_cold {mastered : Code limits → Prop} :
    Achievable weights mastered program 879 111 := by
  exact ⟨program, Equivalent.refl _, derives_cold program _⟩

/-- Mastering the complete division program lowers both charges of the Euclidean
program. Operand transport and the scans remain in the charged suffix. -/
theorem gcd_after_division {mastered : Code limits → Prop} (known : Available mastered InkDivide.program) :
    Achievable weights mastered program 505 18 := by
  let suffix := append handoff scanDivisor
  have division := Derives.reuse (prices := weights) reachesDivision known
    (derives_cold (mastered := mastered) suffix _)
  have body := Derives.sweep
    (derives_cold (mastered := mastered) (.move west .stop : Code limits) _) division
  change Derives weights mastered insideLoop iteration _ _ at body
  have euclid := Derives.sweep body .stop
  change Derives weights mastered afterScan (.sweep nonblankDigit iteration .stop) _ _ at euclid
  have total := Derives.sweep
    (derives_cold (mastered := mastered) (.move east .stop : Code limits) _) euclid
  exact ⟨program, Equivalent.refl _, total⟩

end Grade4.InkGcd
