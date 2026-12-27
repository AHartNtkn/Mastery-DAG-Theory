import InkExprRail

/-! Moving one operand from its live stack cell to an arithmetic panel. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south along)
open InkGcd (seq scan)
open InkReduction (stampAt forDigits)

abbrev valuePort := offset 0 0
abbrev progressPort := offset 0 1

/-- At a value digit, return to the anchor directly under its first digit. -/
def toAnchor : Code limits :=
  seq [slide west (offset 0 (-2)), walkBy south 2]

/-- At a live token, stop at its first uncopied digit. -/
def toUnread : Code limits :=
  seq [walkBy north 2, scan progressPort east]

/-- The destination writer starts and finishes at the pending operator anchor. -/
def ferryDigit (deposit : Digit → Code limits) (digit : Digit) : Code limits :=
  seq [stampAt progressPort 1, toAnchor, seekPending, deposit digit, seekLive, toUnread]

def gather (deposit : Digit → Code limits) : Code limits :=
  seq [seekLive, toUnread, forDigits valuePort (ferryDigit deposit),
    toAnchor, retire, seekPending]

theorem toAnchor_runs {input : Board limits} {width i j : Nat} {tokens : List Token}
    (rail : Rail input width tokens) (inside : i < tokens.length)
    (distance : (j : Int) < pitch width)
    (cursor : input.pos = (anchor width i+(j : Int), 2)) :
    ∃ output actions, Runs toAnchor input (output,true) actions ∧
      output.pos = (anchor width i,0) ∧ output.ink = input.ink := by
  have track (k : Nat) (within : k ≤ j) :
      sees {input with pos := along input.pos west k} (.isGlyph (offset 0 (-2)) gap) =
        decide (k < j) := by
    have sampled : sample {input with pos := along input.pos west k} (offset 0 (-2)) =
        input.ink (anchor width i+((j : Int)-(k : Int)),0) := by
      simp [sample, along, cursor, shift, Int.sub_eq_add_neg, Int.add_assoc]
    rw [sees, sampled]
    by_cases before : k < j
    · rw [rail.gapCell i inside _ (by omega) (by omega)]
      simp [before]
    · have same : j = k := by omega
      subst k
      simp [rail.anchor_no_gap i (by omega)]
  obtain ⟨middle, front, scanned, ink, atStart⟩ := InkDivide.scan_runs _ west input j track
  obtain ⟨output, tail, walked, same, atAnchor⟩ := InkDivide.walkBy_runs south 2 middle
  obtain ⟨actions, ran⟩ := runs_then ⟨front, scanned⟩ ⟨tail, walked⟩
  exact ⟨output,actions,ran,by simp [atAnchor, atStart, along, cursor, shift, Int.add_assoc] <;> omega,
    same.trans ink⟩

theorem toUnread_runs {input : Board limits} {width i j : Nat}
    (cursor : input.pos = (anchor width i,0))
    (marks : ∀ k ≤ j, (input.ink (anchor width i+(k : Int),3)).isSome = decide (k < j)) :
    ∃ output actions, Runs toUnread input (output,true) actions ∧
      output.pos = (anchor width i+(j : Int),2) ∧ output.ink = input.ink := by
  obtain ⟨middle, front, walked, ink, atRow⟩ := InkDivide.walkBy_runs north 2 input
  have atRow' : middle.pos = (anchor width i,2) := by simp [atRow, cursor, shift]
  have track (k : Nat) (within : k ≤ j) :
      sees {middle with pos := along middle.pos east k} (.occupied progressPort) =
        decide (k < j) := by
    simpa [sees, sample, along, atRow', shift, ink] using marks k within
  obtain ⟨output, tail, scanned, same, atDigit⟩ := InkDivide.scan_runs _ east middle j track
  obtain ⟨actions, ran⟩ := runs_then ⟨front,walked⟩ ⟨tail,scanned⟩
  exact ⟨output,actions,ran,by simp [atDigit, along, atRow', shift],same.trans ink⟩

end Grade4.InkExpr
