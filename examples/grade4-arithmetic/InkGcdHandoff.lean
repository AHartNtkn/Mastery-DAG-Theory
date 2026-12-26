import InkGcdRows

/-! Correctness of the visible Euclidean operand handoff. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkGcd
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

/-- An aligned workspace during a dividend transfer. The return rail occupies the
negative columns already reached by the shifting dividend. -/
structure ShiftBand (board : Board limits) (y : Int) (shifted : Nat)
    (left right : List Digit) : Prop where
  cursor : board.pos = (0,y)
  dividend : DigitRow board (-(shifted : Int)) (y-2) left
  divisor : DigitRow board 0 y right
  rail : DigitRow board (-(shifted : Int)) (y-3) (List.replicate shifted 0)
  blank : ∀ u v, v < y-3 → board.ink (u,v) = none

private theorem markRail_runs (board : Board limits)
    (fresh : sample board (offset 0 (-4)) = none) :
    ∃ actions, Runs markRail board (write board (offset 0 (-4)) (digitGlyph 0),true) actions := by
  let table : Table limits :=
    ⟨offset 0 (-4), [], by simp, by simp, by decide, [(digitGlyph 0, [])], by decide, by simp⟩
  have filled : fill table board = some (write board (offset 0 (-4)) (digitGlyph 0)) := by
    simp [fill, table, fresh, unanimous, bind, Option.bind, pure, guard, write]
  exact ⟨[.lookup (offset 0 (-4)) [] (sample (write board (offset 0 (-4)) (digitGlyph 0)) (offset 0 (-4)))], ⟨2, [lookup table], by simp [markRail, evaluate, table, filled, bind, Option.bind, pure]⟩⟩

private theorem shiftDividendTail_runs (board edge : Board limits) (y : Int) (k : Nat)
    (left right : List Digit) (ready : ShiftBand board y k left right)
    (edgeInk : edge.ink = board.ink)
    (edgePos : edge.pos = (-(k : Int)+(left.length : Int)-1,y)) :
    ∃ output actions, Runs shiftDividendTail edge (output,true) actions ∧
      ShiftBand output (y-4) (k+1) left right := by
  obtain ⟨moving, c, ranC, inkC, posC⟩ := walkBy_runs south 2 edge
  have movingPos : moving.pos = (-(k : Int)+(left.length : Int)-1,y-2) := by
    simp [posC, edgePos, shift, Int.sub_eq_add_neg]
  have movingInk := inkC.trans edgeInk
  obtain ⟨moved, d, ranD, posD, wroteDividend, rawFrameD⟩ :=
    copy_west_row_runs moving (-(k : Int)) (y-2) left (offset 0 0) (offset (-1) (-4))
      (by decide) rfl (by decide) movingPos
      (by simpa using ready.dividend.congr (fun _ => congrFun movingInk _))
      (fun u => by rw [movingInk]; exact ready.blank u _ (by change y-2+(-4) < y-3; omega))
  have frameD (u v : Int) (outside : v ≠ y-6) : moved.ink (u,v) = moving.ink (u,v) :=
    rawFrameD u v (by change v ≠ y-2+(-4); omega)
  have movedPos : moved.pos = (-(k : Int)-1,y-2) := posD
  obtain ⟨railStart, e, ranE, inkE, posE⟩ := walkBy_runs south 1 moved
  have railPos : railStart.pos = (-(k : Int)-1,y-3) := by
    simp [posE, movedPos, shift] <;> omega
  have railBlank : sample railStart (offset 0 (-4)) = none := by
    change railStart.ink (shift railStart.pos (0,-4)) = none
    rw [railPos, inkE]
    simp only [shift, Int.add_zero]
    rw [frameD _ _ (by omega), movingInk]
    exact ready.blank _ _ (by omega)
  let seeded := write railStart (offset 0 (-4)) (digitGlyph 0)
  have ranF := markRail_runs railStart railBlank
  have seededInk (u v : Int) : seeded.ink (u,v) =
      if (u,v) = (-(k : Int)-1,y-7) then some (digitGlyph 0) else moved.ink (u,v) := by
    simp [seeded, write, railPos, inkE, shift, show y-3+(-4)=y-7 by omega]
  obtain ⟨rail, g, ranG, inkG, posG⟩ := walkBy_runs east 1 seeded
  have railAt : rail.pos = (-(k : Int),y-3) := by
    simp [posG, seeded, write, railPos, shift] <;> omega
  have railSource (i : Nat) : rail.ink (shift (along rail.pos east i) (offset 0 0).val) =
      (List.replicate k (0 : Digit))[i]?.map digitGlyph := by
    simp only [along, shift, railAt, inkG, seededInk, Int.mul_one, Int.mul_zero, Int.add_zero]
    change (if (-(k : Int)+(i : Int),y-3) = (-(k : Int)-1,y-7) then _ else _) = _
    rw [ite_eq_right (fun h => by have := congrArg Prod.snd h; simp at this),
      frameD _ _ (by omega), movingInk]
    exact ready.rail.cell i
  have railTarget (i : Nat) (_ : i < (List.replicate k (0 : Digit)).length) :
      rail.ink (shift (along rail.pos east i) (offset 0 (-4)).val) = none := by
    simp only [along, shift, railAt, inkG, seededInk, Int.mul_one, Int.mul_zero, Int.add_zero]
    change (if (-(k : Int)+(i : Int),y-3+(-4)) = (-(k : Int)-1,y-7) then _ else _) = _
    rw [ite_eq_right (fun h => by have := congrArg Prod.fst h; simp at this; omega),
      frameD _ _ (by omega), movingInk]
    exact ready.blank _ _ (by omega)
  obtain ⟨atOrigin, h, ranH, posH, railWritten, railFrame⟩ :=
    transferRow_runs (offset 0 0) (offset 0 (-4)) (by decide) east rfl (by decide) id
      rail (List.replicate k (0 : Digit)) railSource railTarget
  have railAddr (i : Nat) :
      shift (along rail.pos east i) (offset 0 (-4)).val = (-(k : Int)+(i : Int),y-7) := by
    simp [along, shift, railAt, show y-3+(-4)=y-7 by omega]
  have otherRows (u v : Int) (different : v ≠ y-7) : atOrigin.ink (u,v) = moved.ink (u,v) := by
    rw [railFrame, inkG, seededInk, ite_eq_right (fun same => different (congrArg Prod.snd same))]
    intro i _ same
    rw [railAddr] at same
    exact different (congrArg Prod.snd same)
  have newRail : DigitRow atOrigin (-((k+1 : Nat) : Int)) (y-7)
      (List.replicate (k+1) 0) := by
    intro u
    by_cases atFirst : u = -(k : Int)-1
    · subst u
      rw [railFrame, inkG, seededInk]
      · rw [ite_eq_left rfl, ite_eq_left (by omega),
          show -(k : Int)-1-(-((k+1 : Nat) : Int)) = 0 by omega]
        simp
      · intro i _ same
        rw [railAddr] at same
        have := congrArg Prod.fst same
        simp at this
        omega
    · by_cases inside : -(k : Int) ≤ u ∧ u < 0
      · let i := (u+(k : Int)).toNat
        have atIndex : (u,y-7) = shift (along rail.pos east i) (offset 0 (-4)).val := by
          rw [railAddr]
          congr 1
          dsimp [i]
          omega
        have bounded : i < k := by dsimp [i]; omega
        have glyphAt := railWritten i (by simpa using bounded)
        rw [← atIndex] at glyphAt
        rw [glyphAt]
        rw [ite_eq_left (show -((k+1 : Nat) : Int) ≤ u by omega),
          List.getElem?_eq_getElem (show i < (List.replicate k (0 : Digit)).length by simpa),
          List.getElem?_eq_getElem
            (show (u - -((k+1 : Nat) : Int)).toNat < (List.replicate (k+1) (0 : Digit)).length by simp; omega)]
        simp
      · rw [railFrame, inkG, seededInk, ite_eq_right (fun same => atFirst (congrArg Prod.fst same)),
          frameD _ _ (by omega), movingInk, ready.blank _ _ (by omega)]
        · split
          · rw [List.getElem?_eq_none (by simp; omega)]
            rfl
          · rfl
        · intro i bound same
          rw [railAddr] at same
          simp at bound
          have := congrArg Prod.fst same
          simp at this
          omega
  obtain ⟨head, j, ranJ, inkJ, posJ⟩ := walkBy_runs north 3 atOrigin
  have atHead : head.pos = (0,y) := by
    simp [posJ, posH, along, shift, railAt] <;> omega
  have headRow : DigitRow head 0 y right :=
    ready.divisor.congr (fun u => by
      rw [inkJ, otherRows _ _ (by omega), frameD _ _ (by omega), movingInk])
  have headFresh (u : Int) : head.ink (u,y-4) = none := by
    rw [inkJ, otherRows _ _ (by omega), frameD _ _ (by omega), movingInk]
    exact ready.blank _ _ (by omega)
  obtain ⟨new, l, ranL, posL, wroteDivisor, rawFrameL⟩ :=
    copy_right_row_runs head 0 y right (offset 0 0) (offset 0 (-4)) (by decide) rfl rfl (by decide)
      id atHead (by simpa using headRow) (by simpa [Int.sub_eq_add_neg] using headFresh)
  have frameL (u v : Int) (outside : v ≠ y-4) : new.ink (u,v) = head.ink (u,v) :=
    rawFrameL u v (by change v ≠ y+(-4); omega)
  obtain ⟨output, m, ranM, inkM, posM⟩ := walkBy_runs south 4 new
  have done := runs_then ⟨c, ranC⟩
    (runs_then ⟨d, ranD⟩ (runs_then ⟨e, ranE⟩ (runs_then ranF (runs_then ⟨g, ranG⟩
      (runs_then ⟨h, ranH⟩ (runs_then ⟨j, ranJ⟩ (runs_then ⟨l, ranL⟩ ⟨m, ranM⟩)))))))
  obtain ⟨actions, ran⟩ := done
  refine ⟨output, actions, ran, ?_, ?_, ?_, ?_, ?_⟩
  · simp [posM, posL, shift, Int.sub_eq_add_neg]
  · have carried := wroteDividend.congr (fun u => by
      rw [inkM]
      exact (frameL _ _ (by change y-2+(-4) ≠ y-4; omega)).trans
        ((congrFun inkJ _).trans (otherRows _ _ (by change y-2+(-4) ≠ y-7; omega))))
    simpa [show -(k : Int)+(offset (-1) (-4)).val.1 = -((k+1 : Nat) : Int) by
      change -(k : Int)+(-1) = -((k+1 : Nat) : Int); omega,
      show y-2+(offset (-1) (-4)).val.2 = y-4-2 by change y-2+(-4) = y-4-2; omega] using carried
  · rw [show y-4 = y+(offset 0 (-4)).val.2 by rfl, ← List.map_id right]
    exact wroteDivisor.congr (fun u => congrFun inkM _)
  · rw [show y-4-3 = y-7 by omega]
    exact newRail.congr (fun u => by rw [inkM, frameL _ _ (by omega), inkJ])
  · intro u v below
    rw [inkM, frameL _ _ (by omega), inkJ, otherRows _ _ (by omega), frameD _ _ (by omega), movingInk]
    exact ready.blank _ _ (by omega)

/-- A shift preserves both operand values and extends the return rail by one cell. -/
theorem shiftDividend_runs (board : Board limits) (y : Int) (k : Nat) (left right : List Digit)
    (ready : ShiftBand board y k left right) (bound : k ≤ left.length) :
    ∃ output actions, Runs shiftDividend board (output,true) actions ∧
      ShiftBand output (y-4) (k+1) left right := by
  let width := left.length
  let remaining := width-k
  obtain ⟨start, a, ranA, inkA, posA⟩ := walkBy_runs west 1 board
  have atStart : start.pos = (-1,y) := by simp [posA, ready.cursor, shift]
  have detects (i : Nat) (inside : i ≤ remaining) :
      sees { start with pos := along start.pos east i } (.occupied (offset 1 (-2))) =
        decide (i < remaining) := by
    change (start.ink (shift (along start.pos east i) (1,-2))).isSome = _
    have loc : shift (along start.pos east i) (1,-2) = (-((k : Int))+(i+k : Nat),y-2) := by
      simp [along, shift, atStart] <;> omega
    rw [loc, inkA, ready.dividend.cell (i+k)]
    by_cases more : i < remaining
    · rw [List.getElem?_eq_getElem (by dsimp [remaining, width] at *; omega)]
      simp [more]
    · rw [List.getElem?_eq_none (by dsimp [remaining, width] at *; omega)]
      simp [more]
  obtain ⟨edge, b, ranB, inkB, posB⟩ := scan_runs (.occupied (offset 1 (-2))) east start remaining detects
  have edgePos : edge.pos = (-(k : Int)+(left.length : Int)-1,y) := by
    simp [posB, along, shift, atStart, remaining, width] <;> omega
  obtain ⟨output, c, ranC, result⟩ := shiftDividendTail_runs board edge y k left right ready
    (inkB.trans inkA) edgePos
  obtain ⟨actions, ran⟩ := runs_then ⟨a, ranA⟩ (runs_then ⟨b, ranB⟩ ⟨c, ranC⟩)
  exact ⟨output, actions, ran, result⟩

/-- Load the next full division band from the shifted dividend and aligned divisor. -/
theorem loadDivision_runs (board : Board limits) (y : Int) (left right : List Digit)
    (ready : ShiftBand board y (left.length+1) left right) :
    ∃ output actions, Runs loadDivision board (output,true) actions ∧
      Band output (y-10) (right.map (fun d => (0,d))) left.reverse [] false := by
  obtain ⟨shelf, a, ranA, posA, shelfRow, frameA⟩ :=
    copy_right_row_runs board 0 y right (offset 0 0) (offset 0 (-4)) (by decide) rfl rfl (by decide)
      id ready.cursor (by simpa using ready.divisor)
      (fun u => ready.blank _ _ (by change y+(-4) < y-3; omega))
  have shelfFresh (u v : Int) (below : v < y-4) : shelf.ink (u,v) = none := by
    rw [frameA _ _ (by change v ≠ y+(-4); omega)]
    exact ready.blank _ _ (by omega)
  obtain ⟨copies, b, ranB, inkB, posB⟩ := walkBy_runs south 8 shelf
  have copiesAt : copies.pos = (0,y-8) := by simp [posB, posA, shift, Int.sub_eq_add_neg]
  have copiesRow : DigitRow copies 0 (y-8+4) right := by
    rw [show y-8+4 = y+(offset 0 (-4)).val.2 by change y-8+4=y+(-4); omega, ← List.map_id right]
    exact shelfRow.congr (fun u => congrFun inkB _)
  obtain ⟨withDivisor, c, ranC, posC, divisorRow, frameC⟩ :=
    copy_right_row_runs copies 0 (y-8) right (offset 0 4) (offset 0 (-4)) (by decide) rfl rfl
      (by decide) id copiesAt copiesRow
      (fun u => by rw [inkB]; exact shelfFresh _ _ (by change y-8+(-4) < y-4; omega))
  have preserveC (u v : Int) (elsewhere : v ≠ y-12) : withDivisor.ink (u,v) = shelf.ink (u,v) :=
    (frameC u v (by change v ≠ y-8+(-4); omega)).trans (congrFun inkB _)
  have seedSource := copiesRow.congr (fun u => frameC u (y-8+4) (by change y-8+4 ≠ y-8+(-4); omega))
  obtain ⟨withZero, d, ranD, posD, zeroRow, frameD⟩ :=
    copy_right_row_runs withDivisor 0 (y-8) right (offset 0 4) (offset 0 (-2)) (by decide) rfl rfl
      (by decide) (fun _ => 0) posC seedSource
      (fun u => by
        change withDivisor.ink (u,y-8+(-2)) = none
        rw [preserveC _ _ (by omega)]
        exact shelfFresh _ _ (by omega))
  have preserveD (u v : Int) (elsewhere : v ≠ y-10) :
      withZero.ink (u,v) = withDivisor.ink (u,v) :=
    frameD u v (by change v ≠ y-8+(-2); omega)
  obtain ⟨level, e, ranE, inkE, posE⟩ := walkBy_runs north 2 withZero
  obtain ⟨atLeft, f, ranF, inkF, posF⟩ := walkBy_runs west 2 level
  have atLeftPos : atLeft.pos = (-2,y-6) := by
    simp [posF, posE, posD, shift] <;> omega
  have atLeftInk := inkF.trans inkE
  have sourceLeft : DigitRow atLeft (-((left.length+1 : Nat) : Int)) (y-2) left :=
    ready.dividend.congr (fun u => by
      rw [atLeftInk, preserveD _ _ (by omega), preserveC _ _ (by omega)]
      exact frameA _ _ (by change y-2 ≠ y+(-4); omega))
  have fromAddr (i : Nat) :
      shift (along atLeft.pos west i) (offset 0 4).val = (-2-(i : Int),y-2) := by
    simp [along, shift, atLeftPos] <;> omega
  have toAddr (i : Nat) :
      shift (along atLeft.pos west i) (offset 0 (-4)).val = (-2-(i : Int),y-10) := by
    simp [along, shift, atLeftPos] <;> omega
  have zeroOnLeft (u : Int) (negative : u < 0) : atLeft.ink (u,y-10) = none := by
    rw [atLeftInk, show y-10 = y-8+(offset 0 (-2)).val.2 by change y-10=y-8+(-2); omega]
    exact zeroRow.before _ negative
  obtain ⟨withLeft, g, ranG, posG, written, frameG⟩ :=
    transferRow_runs (offset 0 4) (offset 0 (-4)) (by decide) west rfl (by decide) id atLeft left.reverse
      (fun i => by
        rw [fromAddr, show -2-(i : Int) = -((left.length+1 : Nat) : Int)+(left.length : Int)-1-(i : Int) by omega]
        exact sourceLeft.reverseCell i)
      (fun i _ => by rw [toAddr]; exact zeroOnLeft _ (by omega))
  have preserveG (u v : Int) (outside : v ≠ y-10 ∨ -2 < u) :
      withLeft.ink (u,v) = atLeft.ink (u,v) := by
    apply frameG
    intro i _ same
    rw [toAddr] at same
    have ⟨hx, hy⟩ := Prod.mk.inj same
    omega
  have oldLeft : LeftTrack withLeft (y-2) left.reverse := by
    intro i
    change withLeft.ink (-2-(i : Int),y-2) = _
    rw [preserveG _ _ (.inl (by omega)), ← fromAddr]
    rw [fromAddr, show -2-(i : Int) = -((left.length+1 : Nat) : Int)+(left.length : Int)-1-(i : Int) by omega]
    exact sourceLeft.reverseCell i
  have oldGap : InkDecimal.read withLeft (-1) (y-2) = none := by
    change withLeft.ink (-1,y-2) = none
    rw [preserveG _ _ (.inl (by omega))]
    exact sourceLeft.after _ (by omega)
  obtain ⟨returned, h, ranH, inkH, posH⟩ :=
    rewindLeft_runs (offset 1 4) rfl withLeft (y-6) left.reverse
      (by simp [posG, along, shift, atLeftPos, Int.sub_eq_add_neg])
      (by simpa [show y-6+(offset 1 4).val.2 = y-2 by change y-6+4=y-2; omega] using oldLeft)
      (by simpa [show y-6+(offset 1 4).val.2 = y-2 by change y-6+4=y-2; omega] using oldGap)
  obtain ⟨output, j, ranJ, inkJ, posJ⟩ := walkBy_runs south 4 returned
  have finalInk := inkJ.trans inkH
  obtain ⟨actions, ran⟩ := runs_then ⟨a, ranA⟩ (runs_then ⟨b, ranB⟩ (runs_then ⟨c, ranC⟩
    (runs_then ⟨d, ranD⟩ (runs_then ⟨e, ranE⟩ (runs_then ⟨f, ranF⟩
      (runs_then ⟨g, ranG⟩ (runs_then ⟨h, ranH⟩ ⟨j, ranJ⟩)))))))
  refine ⟨output, actions, ran, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [posJ, posH, shift] <;> omega
  · intro i
    change output.ink ((i : Int),y-10) = _
    rw [finalInk, preserveG _ _ (.inr (by omega)), atLeftInk]
    simpa [Function.comp_def, List.getElem?_map, Option.map_map, show y-8+(-2)=y-10 by omega] using zeroRow.cell i
  · intro i
    change output.ink ((i : Int),y-10-2) = _
    rw [finalInk, preserveG _ _ (.inl (by omega)), atLeftInk, preserveD _ _ (by omega)]
    simpa [Function.comp_def, List.getElem?_map, Option.map_map, Int.sub_eq_add_neg, Int.add_assoc]
      using divisorRow.cell i
  · intro i
    change output.ink (-2-(i : Int),y-10) = _
    rw [finalInk, ← toAddr]
    by_cases inside : i < left.reverse.length
    · simpa using written i inside
    · rw [frameG, toAddr, zeroOnLeft _ (by omega), List.getElem?_eq_none (by omega)]
      · rfl
      · intro j within same
        rw [toAddr, toAddr] at same
        have := congrArg Prod.fst same
        simp at this
        omega
  · intro i
    change output.ink (-2-(i : Int),y-10+1) = none
    rw [finalInk, preserveG _ _ (.inl (by omega)), atLeftInk, preserveD _ _ (by omega), preserveC _ _ (by omega)]
    exact shelfFresh _ _ (by omega)
  · change output.ink (-1,y-10) = none
    rw [finalInk, preserveG _ _ (.inr (by omega))]
    exact zeroOnLeft _ (by omega)
  · intro u v below outside
    change output.ink (u,v) = none
    simp only [BandSlots, List.length_map] at outside
    rw [finalInk]
    by_cases remRow : v = y-10
    · subst v
      have high : (right.length : Int) ≤ u := by omega
      rw [preserveG _ _ (.inr (by omega)), atLeftInk,
        show y-10 = y-8+(offset 0 (-2)).val.2 by change y-10=y-8+(-2); omega]
      exact zeroRow.after _ (by simpa using high)
    · rw [preserveG _ _ (.inl remRow), atLeftInk, preserveD _ _ remRow]
      by_cases divRow : v = y-12
      · subst v
        rw [show y-12 = y-8+(offset 0 (-4)).val.2 by change y-12=y-8+(-4); omega]
        by_cases low : u < 0
        · exact divisorRow.before _ low
        · exact divisorRow.after _ (by simp; omega)
      · rw [preserveC _ _ divRow]
        exact shelfFresh _ _ (by omega)

theorem bandDivisorRow {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool}
    (band : Band board y columns digits quotient enabled) :
    DigitRow board 0 (y-2) (columns.map Prod.snd) := by
  intro u
  by_cases h : 0 ≤ u
  · have atNat : ((u.toNat : Nat) : Int) = u := by omega
    rw [ite_eq_left h]
    simpa [InkDecimal.read, atNat, List.getElem?_map, Option.map_map] using band.divisor u.toNat
  · rw [ite_eq_right h]
    exact band.blank _ _ (by omega) (by unfold BandSlots; omega)

private theorem bandRemainderRow {board : Board limits} {y : Int} {columns : Columns}
    {quotient : List Digit} (band : Band board y columns [] quotient false) :
    DigitRow board 0 y (columns.map Prod.fst) := by
  intro u
  by_cases h : 0 ≤ u
  · have atNat : ((u.toNat : Nat) : Int) = u := by omega
    rw [ite_eq_left h]
    simpa [InkDecimal.read, atNat, List.getElem?_map, Option.map_map] using band.remainder u.toNat
  · rw [ite_eq_right h]
    by_cases flag : u = -1
    · subst u
      exact band.flagMark
    · have addr : -2-(((-2-u).toNat : Nat) : Int) = u := by omega
      have empty := band.unreadTrack (-2-u).toNat
      rw [addr] at empty
      exact empty

/-- Copy the old divisor and the written remainder into the next division's operands. -/
theorem handoff_runs (board scanned : Board limits) (y : Int) (columns : Columns) (quotient : List Digit)
    (band : Band board y columns [] quotient false)
    (cursor : scanned.pos = ((columns.length : Int),y)) (ink : scanned.ink = board.ink) :
    ∃ output actions y', Runs handoff scanned (output,true) actions ∧ y' < y ∧
      Band output y' (columns.map (fun pair => (0,pair.1))) (columns.map Prod.snd).reverse [] false := by
  let left := columns.map Prod.snd
  let right := columns.map Prod.fst
  have start : ShiftBand board y 0 left right := by
    refine ⟨band.cursor, bandDivisorRow band, bandRemainderRow band, ?_, ?_⟩
    · intro u
      have blank := band.blank u (y-3) (by omega) (by unfold BandSlots; omega)
      simpa [InkDecimal.read] using blank
    · intro u v below
      exact band.blank _ _ (by omega) (by unfold BandSlots; omega)
  obtain ⟨edge, move, moved, edgeInk, edgePos⟩ := walkBy_runs west 1 scanned
  obtain ⟨shifted, shiftWork, shiftedRun, shiftedBand⟩ :=
    shiftDividendTail_runs board edge y 0 left right start (edgeInk.trans ink)
      (by simp [edgePos, cursor, shift, left, Int.sub_eq_add_neg])
  obtain ⟨a, ranA⟩ := runs_then ⟨move, moved⟩ ⟨shiftWork, shiftedRun⟩
  let invariant (i : Nat) (board : Board limits) :=
    ShiftBand board (y-4*(i+1 : Nat)) (i+1) left right
  let sensor : Sensor limits := .occupied (offset (-1) (-2))
  have advance (i : Nat) (before : i < left.length) (input : Board limits) (ready : invariant i input) :
      sees input sensor = true ∧
        ∃ output actions, Runs shiftDividend input (output,true) actions ∧ invariant (i+1) output := by
    have occupied : sample input (offset (-1) (-2)) = some (digitGlyph left[i]) := by
      change input.ink (shift input.pos (-1,-2)) = _
      rw [ready.cursor]
      have atSite : shift (0,y-4*(i+1 : Nat)) (-1,-2) =
          (-((i+1 : Nat) : Int)+(i : Int),y-4*(i+1 : Nat)-2) := by
        simp [shift] <;> omega
      rw [atSite, ready.dividend.cell i, List.getElem?_eq_getElem before]
      rfl
    obtain ⟨output, actions, ran, next⟩ :=
      shiftDividend_runs input _ (i+1) left right ready (by omega)
    refine ⟨by simp [sensor, sees, occupied], output, actions, ran, ?_⟩
    change ShiftBand output (y-4*((i+1)+1 : Nat)) (i+1+1) left right
    simpa only [show y-4*((i+1)+1 : Nat) = y-4*(i+1 : Nat)-4 by simp [Int.natCast_add, Int.mul_add] <;> omega] using next
  have halt (input : Board limits) (ready : invariant left.length input) :
      sees input sensor = false := by
    have vacant : sample input (offset (-1) (-2)) = none := by
      change input.ink (shift input.pos (-1,-2)) = _
      rw [ready.cursor]
      have blank := ready.dividend.after (-1) (by omega)
      simpa [shift, Int.sub_eq_add_neg] using blank
    simp [sensor, sees, vacant]
  obtain ⟨aligned, b, ranB, finalShift⟩ :=
    sweep_runs sensor shiftDividend invariant left.length advance halt shifted shiftedBand
  obtain ⟨output, c, ranC, loaded⟩ := loadDivision_runs aligned _ left right finalShift
  obtain ⟨tail, ranTail⟩ := runs_then ⟨b, ranB⟩ ⟨c, ranC⟩
  obtain ⟨actions, ran⟩ := runs_then ⟨a, ranA⟩ ⟨tail, ranTail⟩
  exact ⟨output, actions, y-4*(left.length+1 : Nat)-10, ran, by omega, by simpa [left, right, List.map_map, Function.comp_def] using loaded⟩

end Grade4.InkGcd
