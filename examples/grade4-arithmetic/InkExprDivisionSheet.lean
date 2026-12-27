import InkExprDivisionOperands
import InkExprDivisionPanel

/-! The two loaded expression operands form the ordinary long-division band. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Grade4.InkExpr

open Ink InkDecimal InkBand
open InkDivide (Band BandSlots)
open InkReduction (stageReference quotientRegion)

theorem divisionWorksheet_of_load (input divisorBoard board : Board limits) (head : Int)
    (width rhs lhs left right : Nat)
    (rightLoaded : LoadedPrefix input width rhs (paddedDigits right width)
      (divisorSites head) width divisorBoard.ink)
    (leftLoaded : LoadedPrefix divisorBoard width lhs (paddedDigits left width)
      (dividendSites head width) width board.ink)
    (blank : ∀ u v : Int, head-(width : Int)-3 ≤ u → v ≤ -16 → input.ink (u,v) = none) :
    Band (stageReference board head (-20) width) 0
      (paddedColumns 0 right width) (paddedDigits left width).reverse [] false := by
  let a := paddedDigits left width
  let b := paddedDigits right width
  let cols := paddedColumns 0 right width
  let localBoard := stageReference board head (-20) width
  have al : a.length = width := paddedDigits_length _ _
  have bl : b.length = width := paddedDigits_length _ _
  have colsLen : cols.length = width := paddedColumns_length _ _ _
  have localInk (u v : Int) (inside : quotientRegion width (u,v)) :
      InkDecimal.read localBoard u v = board.ink (head+u,v-20) := by
    simp [localBoard, stageReference, InkDecimal.read, inside, Int.add_comm u head, Int.sub_eq_add_neg]
  have noLeft (i : Nat) (p : Site) (f : Digit → Glyph limits)
      (member : dividendSites head width i p = some f) (hi : i < width) :
      p.1 < head ∧ p.2 = -20 := by
    rw [dividendSupport member]
    dsimp
    omega
  have good (p : Site) (low : p.2 ≤ -16) (horizontal : head-(width : Int)-3 ≤ p.1)
      (safeR : ∀ i < width, divisorSites head i p = none)
      (safeL : ∀ i < width, dividendSites head width i p = none) : board.ink p = none := by
    have noMarks (source : Nat) : ¬ SourceMarks width source width p := by
      unfold SourceMarks
      rintro (bad | bad)
      · have atMark := congrArg Prod.snd bad
        dsimp at atMark
        omega
      · omega
    rw [leftLoaded.outside p (by simpa using noMarks lhs) (fun i hi => safeL i (by simpa using hi)),
      rightLoaded.outside p (by simpa using noMarks rhs) (fun i hi => safeR i (by simpa using hi))]
    exact blank _ _ horizontal low
  have empty (u v : Int) (within : quotientRegion width (u,v))
      (below : v ≤ 4) (out : ¬ BandSlots 0 cols.length u v) :
      board.ink (head+u,v-20) = none := by
    have horizontal : -(width : Int)-3 ≤ u := by
      unfold quotientRegion at within
      dsimp at within
      omega
    apply good _ (by dsimp; omega) (by dsimp; omega)
    · intro i hi
      cases h : divisorSites head i (head+u,v-20) with
      | none => rfl
      | some f =>
        rcases divisorSupport h with h | h | h <;>
          have eqX := congrArg Prod.fst h <;> have eqY := congrArg Prod.snd h <;>
            simp only [BandSlots, colsLen, Int.zero_sub, Int.zero_add] at out <;>
              dsimp at eqX eqY <;> omega
    · intro i hi
      cases h : dividendSites head width i (head+u,v-20) with
      | none => rfl
      | some f =>
        have h := dividendSupport h
        have eqX := congrArg Prod.fst h
        have eqY := congrArg Prod.snd h
        dsimp at eqX eqY
        simp only [BandSlots, colsLen, Int.zero_sub, Int.zero_add] at out
        omega
  have readRight (i : Nat) (hi : i < width) :
      board.ink (head+(i : Int),-22) = some (digitGlyph (b[i]'(by omega))) := by
    have avoid : ¬ SourceMarks width lhs a.length (head+(i : Int),-22) := by simp [SourceMarks]
    rw [leftLoaded.outside _ avoid (fun j hj => by simp [dividendSites])]
    simpa [hi] using rightLoaded.destination i (by omega : i < b.length) _ digitGlyph
      (by simp [divisorSites])
  have readZero (i : Nat) (hi : i < width) :
      board.ink (head+(i : Int),-20) = some (digitGlyph 0) := by
    have avoid : ¬ SourceMarks width lhs a.length (head+(i : Int),-20) := by simp [SourceMarks]
    rw [leftLoaded.outside _ avoid (fun j hj => by
      cases h : dividendSites head width j (head+(i : Int),-20) with
      | none => rfl
      | some f =>
        have shape := noLeft j _ f h (by simpa using hj)
        dsimp at shape
        omega)]
    simpa [hi] using rightLoaded.destination i (by omega : i < b.length) _ (fun _ => digitGlyph 0)
      (by simp [divisorSites])
  have zeroDigits (i : Nat) (hi : i < width) : (paddedDigits 0 width)[i]? = some 0 := by
    rw [paddedDigits_get, ite_eq_left hi]
    apply congrArg some
    apply Fin.ext
    simp [InkMultiply.digitAt, units]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have within : quotientRegion width ((i : Int),0) := by unfold quotientRegion; simp
    change InkDecimal.read localBoard (i : Int) 0 = (cols[i]?).map (digitGlyph ∘ Prod.fst)
    rw [localInk _ _ within]
    change board.ink (head+(i : Int),-20) = _
    by_cases hi : i < width
    · rw [readZero i hi, ← Option.map_map, ← List.getElem?_map, paddedColumns_left, zeroDigits i hi]
      rfl
    · have slot : ¬ BandSlots 0 cols.length (i : Int) 0 := by simp [BandSlots, colsLen, hi]
      rw [show board.ink (head+(i : Int),-20) = none from empty _ _ within (by decide) slot,
        List.getElem?_eq_none (by omega)]
      rfl
  · intro i
    have within : quotientRegion width ((i : Int),-2) := by unfold quotientRegion; simp
    change InkDecimal.read localBoard (i : Int) (-2) = (cols[i]?).map (digitGlyph ∘ Prod.snd)
    rw [localInk _ _ within]
    change board.ink (head+(i : Int),-22) = _
    by_cases hi : i < width
    · rw [readRight i hi, ← Option.map_map, ← List.getElem?_map, paddedColumns_right,
        List.getElem?_eq_getElem (show i < (paddedDigits right width).length by simpa using hi)]
      rfl
    · have slot : ¬ BandSlots 0 cols.length (i : Int) (-2) := by simp [BandSlots, colsLen, hi]
      rw [show board.ink (head+(i : Int),-22) = none from empty _ _ within (by decide) slot,
        List.getElem?_eq_none (by omega)]
      rfl
  · intro i
    by_cases inside : i < width
    · let j := width-1-i
      have jWithin : j < width := by dsimp [j]; omega
      have dest : head-1-(width : Int)+(j : Int) = head+(-2-(i : Int)) := by dsimp [j]; omega
      have within : quotientRegion width (-2-(i : Int),0) := by unfold quotientRegion; dsimp; omega
      have chosen : dividendSites head width j (head+(-2-(i : Int)),-20) = some digitGlyph := by
        simp [dividendSites, dest]
      rw [localInk _ _ within]
      have atDigit := leftLoaded.destination j (show j < a.length by omega)
        (head+(-2-(i : Int)),-20) digitGlyph chosen
      rw [ite_eq_left jWithin] at atDigit
      have reversed : a.reverse[i]? = a[j]? :=
        List.getElem?_reverse' (show i+j+1 = a.length by dsimp [j]; omega)
      rw [reversed, List.getElem?_eq_getElem (show j < a.length by omega)]
      exact atDigit
    · have noDigit : a.reverse[i]? = none := List.getElem?_eq_none (by simp [al]; omega)
      rw [noDigit]
      by_cases within : quotientRegion width (-2-(i : Int),0)
      · rw [localInk _ _ within]
        apply good _ (by dsimp; omega) (by unfold quotientRegion at within; dsimp at within ⊢; omega)
        · intro j _
          have other : head+(-2-(i : Int)) ≠ head+(j : Int) := by omega
          simp [divisorSites, other]
        · intro j hj
          have other : head+(-2-(i : Int)) ≠ head-1-(width : Int)+(j : Int) := by omega
          simp [dividendSites, other]
      · simp [stageReference, InkDecimal.read, within]
  · intro i
    change InkDecimal.read localBoard (-2-(i : Int)) 1 = none
    by_cases within : quotientRegion width (-2-(i : Int),1)
    · rw [localInk _ _ within]
      apply good _ (by dsimp; omega) (by unfold quotientRegion at within; dsimp at within ⊢; omega)
      · intro j _
        simp [divisorSites]
      · intro j _
        simp [dividendSites]
    · simp [localBoard, stageReference, InkDecimal.read, within]
  · have within : quotientRegion width (-1,0) := by unfold quotientRegion; dsimp; omega
    rw [localInk _ _ within]
    apply good _ (by dsimp; omega) (by dsimp; omega)
    · intro j _
      simp [divisorSites]
    · intro j hj
      have other : head+-1 ≠ head-1-(width : Int)+(j : Int) := by omega
      simp [dividendSites, other]
  · intro u v below outside
    by_cases within : quotientRegion width (u,v)
    · rw [localInk _ _ within]
      exact empty u v within (by omega) outside
    · simp [stageReference, InkDecimal.read, within]

end Grade4.InkExpr
