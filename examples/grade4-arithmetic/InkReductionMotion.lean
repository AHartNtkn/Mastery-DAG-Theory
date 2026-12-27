import InkReductionDispatch

/-! The local moves and one-cell writes used by fraction routing. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (along walkBy south)
open InkGcd (scan)

/-- A visible run of occupied sites followed by a blank along the scan direction. -/
def ScanSpan (board : Board limits) (start : Site) (port : Offset limits)
    (step : UnitStep) (count : Nat) : Prop :=
  ∀ i ≤ count, (board.ink (shift (along start step i) port.val)).isSome = decide (i < count)

theorem scanSpan_runs (board : Board limits) (start : Site) (port : Offset limits)
    (step : UnitStep) (count : Nat) (cursor : board.pos = start)
    (line : ScanSpan board start port step count) :
    ∃ output actions, Runs (scan port step) board (output,true) actions ∧
      output.pos = along start step count ∧ output.ink = board.ink := by
  obtain ⟨out, actions, ran, ink, atEnd⟩ :=
    InkDivide.scan_runs (.occupied port) step board count
      (fun i hi => by simpa [sees, sample, cursor] using line i hi)
  exact ⟨out, actions, ran, by rwa [cursor] at atEnd, ink⟩

theorem stampAt_runs (input : Board limits) (port : Offset limits) (digit : Digit)
    (blank : sample input port = none) :
    ∃ actions, Runs (stampAt port digit) input (write input port (digitGlyph digit), true) actions := by
  let table : Table limits := ⟨port, [], by simp, by simp, by decide,
    [(digitGlyph digit,[])], by decide +revert, by simp⟩
  have filled : fill table input = some (write input port (digitGlyph digit)) := by
    simp [fill, table, blank, unanimous, bind, Option.bind, pure, guard, write]
  exact ⟨[.lookup port [] (sample (write input port (digitGlyph digit)) port)],
    ⟨2, [lookup table], by simp [stampAt, evaluate, table, filled, bind, Option.bind, pure]⟩⟩

/-- A guide can be traversed back toward its first marked cell. -/
theorem descendGuide_runs (input : Board limits) (x bottom top : Int)
    (nonempty : bottom < top) (cursor : input.pos = (x,top))
    (guide : ∀ v, bottom-1 ≤ v → v ≤ top →
      (input.ink (x,v)).isSome = decide (bottom ≤ v ∧ v < top)) :
    ∃ output actions, Runs descendGuide input (output,true) actions ∧
      output.pos = (x,bottom) ∧ output.ink = input.ink := by
  obtain ⟨below, front, moved, ink, atStart⟩ := InkDivide.walkBy_runs south 1 input
  have start : below.pos = (x,top-1) := by simp [atStart, cursor, shift, Int.sub_eq_add_neg]
  let count := (top-1-bottom).toNat
  have span : ScanSpan below (x,top-1) (offset 0 (-1)) south count := by
    intro i within
    have address : shift (along (x,top-1) south i) (offset 0 (-1)).val =
        (x,top-2-(i : Int)) := by simp [along, shift] <;> omega
    rw [address, ink, guide _ (by dsimp [count] at within; omega) (by omega)]
    by_cases before : i < count
    · have close : bottom ≤ top-2-(i : Int) ∧ top-2-(i : Int) < top := by dsimp [count] at before; omega
      simp [before, close]
    · have past : ¬ (bottom ≤ top-2-(i : Int) ∧ top-2-(i : Int) < top) := by dsimp [count] at before; omega
      simp [before, past]
  obtain ⟨output, tail, scanned, position, finalInk⟩ :=
    scanSpan_runs below (x,top-1) (offset 0 (-1)) south count start span
  obtain ⟨actions, ran⟩ := runs_then ⟨front,moved⟩ ⟨tail,scanned⟩
  exact ⟨output, actions, ran, by simp [position, along, shift, count] <;> omega,
    finalInk.trans ink⟩

theorem scanEast_runs (board : Board limits) (x y stop : Int) (p : Offset limits)
    (cursor : board.pos = (x,y)) (ordered : x ≤ stop)
    (tested : ∀ u, x ≤ u → u ≤ stop →
      (board.ink (u+p.val.1,y+p.val.2)).isSome = decide (u < stop)) :
    ∃ output actions, Runs (scan p east) board (output,true) actions ∧
      output.pos = (stop,y) ∧ output.ink = board.ink := by
  let count := (stop-x).toNat
  have endpoint : x+(count : Int) = stop := by dsimp [count]; omega
  have span : ScanSpan board (x,y) p east count := by
    intro i within
    have address : shift (along (x,y) east i) p.val = (x+(i : Int)+p.val.1,y+p.val.2) := by
      simp [along, shift]
    rw [address, tested _ (by omega) (by omega)]
    by_cases more : i < count
    · simp [more, show x+(i : Int) < stop by omega]
    · simp [more, show ¬ x+(i : Int) < stop by omega]
  obtain ⟨out, actions, ran, pos, ink⟩ := scanSpan_runs board (x,y) p east count cursor span
  exact ⟨out,actions,ran,by simpa [along,shift,endpoint] using pos,ink⟩

theorem scanWest_runs (board : Board limits) (x y stop : Int) (p : Offset limits)
    (cursor : board.pos = (x,y)) (ordered : stop ≤ x)
    (tested : ∀ u, stop ≤ u → u ≤ x →
      (board.ink (u+p.val.1,y+p.val.2)).isSome = decide (stop < u)) :
    ∃ output actions, Runs (scan p west) board (output,true) actions ∧
      output.pos = (stop,y) ∧ output.ink = board.ink := by
  let count := (x-stop).toNat
  have endpoint : x + -(count : Int) = stop := by dsimp [count]; omega
  have span : ScanSpan board (x,y) p west count := by
    intro i within
    have address : shift (along (x,y) west i) p.val = (x-(i : Int)+p.val.1,y+p.val.2) := by
      simp [along, shift, Int.sub_eq_add_neg]
    rw [address, tested _ (by omega) (by omega)]
    by_cases more : i < count
    · simp [more, show stop < x-(i : Int) by omega]
    · simp [more, show ¬ stop < x-(i : Int) by omega]
  obtain ⟨out, actions, ran, pos, ink⟩ := scanSpan_runs board (x,y) p west count cursor span
  exact ⟨out,actions,ran,by simpa [along,shift,endpoint] using pos,ink⟩

theorem ascendGuide_runs (input : Board limits) (x bottom top : Int)
    (ordered : bottom ≤ top) (cursor : input.pos = (x,bottom))
    (guide : ∀ v, bottom ≤ v → v ≤ top →
      (input.ink (x,v)).isSome = decide (v < top)) :
    ∃ output actions, Runs (scan (offset 0 0) north) input (output,true) actions ∧
      output.pos = (x,top) ∧ output.ink = input.ink := by
  let count := (top-bottom).toNat
  have endpoint : bottom+(count : Int) = top := by dsimp [count]; omega
  have sensed : ScanSpan input (x,bottom) (offset 0 0) north count := by
    intro i within
    have address : shift (along (x,bottom) north i) (offset 0 0).val = (x,bottom+(i : Int)) := by
      simp [along, shift]
    rw [address, guide _ (by omega) (by omega)]
    by_cases more : i < count
    · simp [more, show bottom+(i : Int) < top by omega]
    · simp [more, show ¬ bottom+(i : Int) < top by omega]
  obtain ⟨out, actions, ran, pos, ink⟩ :=
    scanSpan_runs input (x,bottom) (offset 0 0) north count cursor sensed
  exact ⟨out,actions,ran,by simpa [along,shift,endpoint] using pos,ink⟩

/-- A right-facing track through its first blank. Work beyond the blank is allowed. -/
def BoundedDigitRow (board : Board limits) (x y : Int) (digits : List Digit) : Prop :=
  ∀ u ≤ x+(digits.length : Int),
    board.ink (u,y) = if x ≤ u then digits[(u-x).toNat]?.map digitGlyph else none

theorem BoundedDigitRow.cell {board : Board limits} {x y : Int} {digits : List Digit}
    (row : BoundedDigitRow board x y digits) (i : Nat) (within : i ≤ digits.length) :
    board.ink (x+(i : Int),y) = digits[i]?.map digitGlyph := by
  rw [row _ (by omega)]
  simp [show x ≤ x+(i : Int) by omega, show x+(i : Int)-x = i by omega]

theorem BoundedDigitRow.after {board : Board limits} {x y : Int} {digits : List Digit}
    (row : BoundedDigitRow board x y digits) :
    board.ink (x+(digits.length : Int),y) = none := by
  rw [row.cell _ (by omega), List.getElem?_eq_none (by omega)]
  rfl

theorem BoundedDigitRow.reverseCell {board : Board limits} {x y : Int} {digits : List Digit}
    (row : BoundedDigitRow board x y digits) (i : Nat) :
    board.ink (x+(digits.length : Int)-1-(i : Int),y) =
      digits.reverse[i]?.map digitGlyph := by
  by_cases inside : i < digits.length
  · let j := digits.length - 1 - i
    have address : x+(digits.length : Int)-1-(i : Int) = x+(j : Int) := by
      dsimp [j]
      omega
    have bound : j < digits.length := by dsimp [j]; omega
    rw [address, row.cell j (by omega), List.getElem?_eq_getElem bound,
      List.getElem?_eq_getElem (by simpa using inside), List.getElem_reverse]
  · rw [row _ (by omega),ite_eq_right (by omega),List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)]
    rfl

theorem BoundedDigitRow.congr {board next : Board limits} {x y : Int} {digits : List Digit}
    (row : BoundedDigitRow board x y digits)
    (unchanged : ∀ u ≤ x+(digits.length : Int), next.ink (u,y) = board.ink (u,y)) :
    BoundedDigitRow next x y digits :=
  fun u within => (unchanged u within).trans (row u within)

/-- The observed portion of a horizontal digit row. The cell immediately to its left
is blank; older ink may lie farther west. -/
structure LocalDigitRow (board : Board limits) (x y : Int) (digits : List Digit) : Prop where
  cells : ∀ i : Nat, board.ink (x+(i : Int),y) = digits[i]?.map digitGlyph
  before : board.ink (x-1,y) = none

/-- Copy a right-facing row at bounded vertical offsets and return to its start.
Only the copied destination cells are written. -/
theorem copyLocalRow_runs (input : Board limits) (x y : Int) (digits : List Digit)
    (source target : Offset limits) (distinct : target ≠ source)
    (alignment : source.val.1 = 0 ∧ target.val.1 = 0)
    (parallel : source.val.2 ≠ target.val.2)
    (transform : Digit → Digit) (cursor : input.pos = (x,y))
    (row : LocalDigitRow input x (y+source.val.2) digits)
    (blank : ∀ i ≤ digits.length, input.ink (x+(i : Int),y+target.val.2) = none) :
    ∃ output actions,
      Runs (InkGcd.copyRightRow source target distinct transform) input (output,true) actions ∧
      output.pos = (x,y) ∧
      (∀ i ≤ digits.length, output.ink (x+(i : Int),y+target.val.2) =
        digits[i]?.map (digitGlyph ∘ transform)) ∧
      ∀ u v, (v ≠ y+target.val.2 ∨ u < x ∨ x+(digits.length : Int) ≤ u) →
        output.ink (u,v) = input.ink (u,v) := by
  have address (p : Offset limits) (aligned : p.val.1 = 0) (i : Nat) :
      shift (along input.pos east i) p.val = (x+(i : Int),y+p.val.2) := by
    simp [along,shift,cursor,aligned]
  have sourceRead (i : Nat) :
      input.ink (shift (along input.pos east i) source.val) = digits[i]?.map digitGlyph := by
    rw [address source alignment.1]
    exact row.cells i
  obtain ⟨edge,a,copied,edgePos,written,frame⟩ :=
    InkDivide.transferRow_runs source target distinct east rfl parallel transform input digits sourceRead
      (fun i hi => by rw [address target alignment.2]; exact blank i (by omega))
  have unchanged (u v : Int) (off : v ≠ y+target.val.2 ∨ u < x ∨ x+(digits.length : Int) ≤ u) :
      edge.ink (u,v) = input.ink (u,v) := by
    apply frame
    intro i hi same
    rw [address target alignment.2] at same
    have ⟨hx,hy⟩ := Prod.mk.inj same
    omega
  have atEdge : edge.pos = (x+(digits.length : Int),y) := by simp [edgePos,along,cursor,shift]
  let previous := offset (-1) source.val.2 (by exact ⟨by decide,source.property.2⟩)
  obtain ⟨out,b,back,pos,ink⟩ :=
    scanWest_runs edge (x+(digits.length : Int)) y x previous atEdge (by omega)
      (fun u lo hi => by
        change (edge.ink (u+(-1),y+source.val.2)).isSome = _
        rw [unchanged _ _ (.inl (by omega))]
        by_cases endAt : u = x
        · subst u
          rw [show x+(-1)=x-1 by omega,row.before]
          simp
        · let i := (u-1-x).toNat
          have addr : u+(-1) = x+(i : Int) := by dsimp [i]; omega
          have within : i < digits.length := by dsimp [i]; omega
          rw [addr,row.cells i,List.getElem?_eq_getElem within]
          simp [show x < u by omega])
  obtain ⟨actions,ran⟩ := runs_then ⟨a,copied⟩ ⟨b,back⟩
  refine ⟨out,actions,ran,pos,?_,?_⟩
  · intro i within
    rw [ink]
    by_cases inside : i < digits.length
    · simpa [address target alignment.2] using written i inside
    · rw [unchanged _ _ (.inr (.inr (by omega))),blank i within,List.getElem?_eq_none (by omega)]
      rfl
  · intro u v off
    rw [ink,unchanged u v off]

end Grade4.InkReduction
