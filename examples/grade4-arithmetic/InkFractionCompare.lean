import InkMultiply
import InkFractionOrder

/-! Cross products on two interleaved tracks, with raw fractions shown independently. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionCompare
open Ink Ink.Preparation InkBand InkDecimal
open InkMultiply (digitAt digitAt_succ height width width_pos width_bound)


private def copy (target source : Offset limits) (distinct : target ≠ source) : Recollection limits :=
  InkMultiply.placeTable InkMultiply.shiftedCopy target [source] (by simp) (by simpa using distinct) rfl

private abbrev relay := offset 0 2

def leftHeaderCopy : Recollection limits := copy relay (offset 2 0) (by decide)
def rightHeaderCopy : Recollection limits := copy (offset 2 2) (offset 0 0) (by decide)

def headerCopies : Code limits := .inferAt leftHeaderCopy (.inferAt rightHeaderCopy .stop)

def retreat : Code limits := .move west (.move west (.move west (.move west .stop)))

def track : Code limits :=
  .sweep InkMultiply.hasAccumulator (InkMultiply.columnFor .interleaved)
    (.sweep (.occupied (offset (-4) (-3))) retreat .stop)

def twoProductsBand : Code limits :=
  append headerCopies (append track (.move east (.move east
    (append track (.move west (.move west (climb 7)))))))

def program : Code limits :=
  .sweep (.occupied (offset 0 0)) twoProductsBand InkFractionOrder.compareRows

def columns (input : FractionForm × FractionForm) : Nat :=
  max (width input.1.num) (width input.2.num) + max (width input.1.den) (width input.2.den)

def bands (input : FractionForm × FractionForm) : Nat :=
  max (width input.1.den) (width input.2.den)

/-- Each fraction's numerator lies along the bottom of its track. Its denominator lies
along the left margin of that same track. Neutral zero padding matches the track sizes. -/
def displayCell (input : FractionForm × FractionForm) (x y : Int) : Option (Glyph limits) :=
  let w := columns input
  let top := 7 * (bands input : Int)
    let right := x%4 = 2
    let f := if right then input.2 else input.1
    let margin := x = 0 ∨ x = 2
    let digitColumn := 0 ≤ x ∧ x < 4*(w : Int) ∧ (x%4 = 0 ∨ right)
    if y = -4 ∧ digitColumn then
      some (digitGlyph (digitAt f.num (x/4).toNat))
    else if y = -3 ∧ digitColumn then some (digitGlyph 0)
    else if margin ∧ 0 ≤ y+4 ∧ y+4 ≤ top ∧ (y+4)%7 = 0 then some (digitGlyph 0)
    else if margin ∧ 0 ≤ y+2 ∧ y+2 < top ∧ (y+2)%7 = 0 then some (digitGlyph 0)
    else if margin ∧ 0 ≤ y ∧ y < top ∧ y%7 = 0 then
      some (digitGlyph (digitAt f.den (y/7).toNat))
    else if x = 0 ∧ y = top - 2 then some (glyph (by decide) (1 : InkFractionOrder.OrderMark))
    else none

def display (input : FractionForm × FractionForm) : Board limits :=
  ⟨fun (x,y) => displayCell input x y, (0,0)⟩

def readout (board : Board limits) : Option Ordering := do
  guard (0 < board.pos.1 ∧ board.pos.1 % 4 = 0 ∧ 0 < board.pos.2 ∧ board.pos.2 % 7 = 0)
  guard (InkDecimal.read board 0 board.pos.2 = none)
  let mark ← sample board InkFractionOrder.currentOrder
  if valid : mark.val < 3 then some (InkFractionOrder.decode ⟨mark.val,valid⟩) else none

private abbrev spacing : InkMultiply.ColumnSpacing := .interleaved
private abbrev col := InkMultiply.columnXFor spacing
private abbrev cell := InkDecimal.read

private def seeded (board : Board limits) (a b : Digit) : Board limits :=
  write (write board relay (digitGlyph b)) (offset 2 2) (digitGlyph a)

private theorem headerCopies_runs (board : Board limits) (y : Int) (a b : Digit)
    (cursor : board.pos = (0,y))
    (left : cell board 0 y = some (digitGlyph a))
    (right : cell board 2 y = some (digitGlyph b))
    (leftFresh : cell board 0 (y+2) = none)
    (rightFresh : cell board 2 (y+2) = none) :
    ∃ out actions, Procedure.Runs headerCopies board (out,true) actions ∧ out = seeded board a b ∧
      ∀ u v, cell out u v =
        if (u,v) = (2,y+2) then some (digitGlyph a)
        else if (u,v) = (0,y+2) then some (digitGlyph b)
        else cell board u v := by
  let leftCopy := copy relay (offset 2 0) (by decide)
  let rightCopy := copy (offset 2 2) (offset 0 0) (by decide)
  let mid := write board relay (digitGlyph b)
  let out := write mid (offset 2 2) (digitGlyph a)
  have copyLeft : fill leftCopy board = some mid := by
    apply unary_fill (apply := id) (a := b) rfl
    · simpa [leftCopy, copy, InkMultiply.placeTable, sample, shift, cursor, InkDecimal.read] using leftFresh
    · have source : sample board (offset 2 0) = some (digitGlyph b) := by
        simpa [sample, shift, cursor, InkDecimal.read] using right
      simp [leftCopy, copy, InkMultiply.placeTable, List.mapM, List.mapM.loop, bind, Option.bind, pure, source]
  have copyRight : fill rightCopy mid = some out := by
    apply unary_fill (apply := id) (a := a) rfl
    · simpa [rightCopy, copy, InkMultiply.placeTable, mid, write, sample, shift, cursor,
        InkDecimal.read] using rightFresh
    · have source : sample mid (offset 0 0) = some (digitGlyph a) := by
        simpa [mid, write, sample, shift, cursor, InkDecimal.read, show y ≠ y+2 by omega] using left
      simp [rightCopy, copy, InkMultiply.placeTable, List.mapM, List.mapM.loop, bind, Option.bind, pure, source]
  refine ⟨out, [.lookup relay [offset 2 0] (sample mid relay),
    .lookup (offset 2 2) [offset 0 0] (sample out (offset 2 2))],
    ⟨3,[lookup leftCopy,lookup rightCopy],?_⟩, rfl, ?_⟩
  · change Procedure.evaluate 3 (.inferAt leftCopy (.inferAt rightCopy .stop)) board = _
    simp only [Procedure.evaluate, copyLeft, copyRight, bind, Option.bind, pure]
    rfl
  · intro u v
    simp [out, mid, InkDecimal.read, write, shift, cursor]

private theorem track_lane {x y w u v} (written : InkMultiply.WritesFor spacing x y w u v) :
    (u-x)%4 = 0 ∨ (u-x)%4 = 1 := by
  obtain ⟨i, _, place⟩ := written
  dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place
  omega

private theorem tracks_disjoint {y w u v}
    (left : InkMultiply.WritesFor spacing 0 y w u v)
    (right : InkMultiply.WritesFor spacing 2 y w u v) : False := by
  have l := track_lane left
  have r := track_lane right
  omega

private theorem retreat_runs (board : Board limits) (x y : Int) (position : board.pos = (x,y)) :
    ∃ out actions, Procedure.Runs retreat board (out,true) actions ∧
      out.pos = (x-4,y) ∧ out.ink = board.ink := by
  let out : Board limits := {board with pos := (x-4,y)}
  refine ⟨out, List.replicate 4 (.move west), ⟨5,List.replicate 4 walk,?_⟩,rfl,rfl⟩
  simp [retreat, Procedure.evaluate, bind, Option.bind, pure, shift, position, out, Int.sub_eq_add_neg]
  omega

private theorem rewindTrack_runs (board : Board limits) (x y : Int) (w acc : Nat)
    (atEnd : board.pos = (col x w,y))
    (row : ∀ i : Nat, i < w → cell board (col x i) (y-3) = some (digitGlyph (digitAt acc i)))
    (leftBlank : cell board (x-4) (y-3) = none) :
    ∃ out actions, Procedure.Runs (.sweep (.occupied (offset (-4) (-3))) retreat .stop)
      board (out,true) actions ∧ out.pos = (x,y) ∧ out.ink = board.ink := by
  let sensor : Sensor limits := .occupied (offset (-4) (-3))
  let inv (i : Nat) (state : Board limits) :=
    state.pos = (x+4*((w : Int)-i),y) ∧ state.ink = board.ink
  have step (i : Nat) (inside : i < w) (state : Board limits) (ready : inv i state) :
      sees state sensor = true ∧
      ∃ out actions, Procedure.Runs retreat state (out,true) actions ∧ inv (i+1) out := by
    let prev := w-(i+1)
    have point : x+4*((w : Int)-i)+ -4 = col x prev := by
      dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, prev]
      omega
    have target : sample state (offset (-4) (-3)) = some (digitGlyph (digitAt acc prev)) := by
      simp only [sample, shift, ready.1, ready.2, point]
      simpa [InkDecimal.read, Int.sub_eq_add_neg] using row prev (by dsimp [prev]; omega)
    obtain ⟨out, actions, ran, moved, sameInk⟩ := retreat_runs state _ y ready.1
    have after : x+4*((w : Int)-i)-4 = x+4*((w : Int)-(i+1 : Nat)) := by omega
    exact ⟨by simp [sensor, sees, target], out, actions, ran, by simpa [after] using moved,
      sameInk.trans ready.2⟩
  have halt (state : Board limits) (ready : inv w state) : sees state sensor = false := by
    have blank : sample state (offset (-4) (-3)) = none := by
      simpa [sample, shift, ready.1, ready.2, InkDecimal.read, Int.sub_eq_add_neg] using leftBlank
    simp [sensor, sees, blank]
  have start : inv 0 board := ⟨by simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] using atEnd,rfl⟩
  obtain ⟨out, actions, ran, position, ink⟩ := sweep_runs sensor retreat inv w step halt board start
  exact ⟨out, actions, ran, by simpa using position, ink⟩

/-- A full track pass accumulates one partial product and returns to its starting column. -/
private theorem track_runs (board : Board limits) (x y : Int) (w a acc : Nat) (b c : Digit)
    (ready : InkMultiply.BandReadyFor spacing board x y w a acc b c)
    (leftBlank : cell board (x-4) (y-3) = none) :
    ∃ out actions, Procedure.Runs track board (out,true) actions ∧ out.pos = (x,y) ∧
      (∀ i : Nat, i < w → cell out (col x i) (y+4) =
        some (digitGlyph (digitAt (a*b.val+acc+c.val) i))) ∧
      (∀ i : Nat, i < w → cell out (col x (i+1)) (y+3) =
        some (digitGlyph (digitAt a i))) ∧
      (∀ u v, ¬ InkMultiply.WritesFor spacing x y w u v → cell out u v = cell board u v) := by
  obtain ⟨middle, front, ran, atEnd, digits, shifted, untouched⟩ :=
    InkMultiply.bandFor_runs spacing w board x y a acc b c ready
  have outside (i : Int) (aligned : (i-x)%4 = 0) : ¬ InkMultiply.WritesFor spacing x y w i (y-3) := by
    rintro ⟨j, _, place⟩
    dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, InkMultiply.ColumnSpacing.relayY] at place
    omega
  have readable (i : Nat) (inside : i < w) :
      cell middle (col x i) (y-3) = some (digitGlyph (digitAt acc i)) := by
    have aligned : (col x i-x)%4 = 0 := by
      dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride]
      omega
    exact (untouched (col x i) (y-3) (outside _ aligned)).trans (by simpa [inside] using ready.accumulator i (by omega))
  have beginning : cell middle (x-4) (y-3) = none :=
    (untouched _ _ (outside _ (by omega))).trans leftBlank
  obtain ⟨out, tail, rewound, pos, sameInk⟩ :=
    rewindTrack_runs middle x y w acc atEnd readable beginning
  obtain ⟨actions, executed⟩ := runs_then ⟨front,ran⟩ ⟨tail,rewound⟩
  exact ⟨out, actions, executed, pos,
    fun i inside => by simpa [InkDecimal.read, sameInk] using digits i inside,
    fun i inside => by simpa [InkDecimal.read, sameInk] using shifted i inside,
    fun u v away => by simpa [InkDecimal.read, sameInk] using untouched u v away⟩

def bandWrites (y : Int) (w : Nat) (u v : Int) : Prop :=
  InkMultiply.WritesFor spacing 0 y w u v ∨ InkMultiply.WritesFor spacing 2 y w u v ∨
    (u = 0 ∨ u = 2) ∧ v = y+2

private theorem bandWrites_disjoint (j k w : Nat) (u v : Int) (earlier : j < k)
    (old : bandWrites (height j) w u v) (new : bandWrites (height k) w u v) : False := by
  have shape (n : Nat) (marked : bandWrites (height n) w u v) :
      (u%2 = 1 ∧ height n-4 ≤ v ∧ v ≤ height n+1) ∨
      (u%2 = 0 ∧ (v = height n+4 ∨ v = height n-1 ∨ v = height n+1 ∨
        v = height n+2 ∨ v = height n-2 ∨ v = height n+3)) := by
    rcases marked with marked | marked | ⟨margin, relay⟩
    · obtain ⟨i, _, place⟩ := marked
      dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
        InkMultiply.ColumnSpacing.relayY] at place
      omega
    · obtain ⟨i, _, place⟩ := marked
      dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
        InkMultiply.ColumnSpacing.relayY] at place
      omega
    · omega
  have prior := shape j old
  have later := shape k new
  dsimp [height] at prior later
  omega

private theorem copy_place_outside_track (x u : Int) (width : Nat) (y : Int)
    (lane : x = 0 ∨ x = 2) (margin : u = 0 ∨ u = 2) :
    ¬ InkMultiply.WritesFor spacing x y width u (y+2) := by
  rintro ⟨i, _, place⟩
  dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
    InkMultiply.ColumnSpacing.relayY] at place
  omega

private theorem horizontalPair_runs (step : UnitStep) (board : Board limits) :
    ∃ out actions, Procedure.Runs (.move step (.move step .stop)) board (out,true) actions ∧
      out.ink = board.ink ∧ out.pos = (board.pos.1+2*step.val.1,board.pos.2+2*step.val.2) := by
  let out : Board limits := {board with pos := shift (shift board.pos step.val) step.val}
  refine ⟨out,[.move step,.move step],⟨3,[walk,walk],rfl⟩,rfl,?_⟩
  dsimp [out, shift]
  exact Prod.ext (by omega) (by omega)

private theorem twoProductsBand_runs (board : Board limits) (y : Int) (w a b accLeft accRight : Nat)
    (leftDen rightDen : Digit)
    (cursor : board.pos = (0,y))
    (left : cell board 0 y = some (digitGlyph leftDen))
    (right : cell board 2 y = some (digitGlyph rightDen))
    (leftFresh : cell board 0 (y+2) = none)
    (rightFresh : cell board 2 (y+2) = none)
    (leftMargin : cell board (-4) (y-3) = none)
    (rightMargin : cell board (-2) (y-3) = none)
    (first : InkMultiply.BandReadyFor spacing (seeded board leftDen rightDen) 0 y w a accLeft rightDen 0)
    (second : InkMultiply.BandReadyFor spacing
      {seeded board leftDen rightDen with pos := (2,y)} 2 y w b accRight leftDen 0) :
    ∃ out actions, Procedure.Runs twoProductsBand board (out,true) actions ∧ out.pos = (0,y+7) ∧
      (∀ i : Nat, i < w → cell out (col 0 i) (y+4) =
        some (digitGlyph (digitAt (a*rightDen.val+accLeft) i))) ∧
      (∀ i : Nat, i < w → cell out (col 2 i) (y+4) =
        some (digitGlyph (digitAt (b*leftDen.val+accRight) i))) ∧
      (∀ i : Nat, i < w → cell out (col 0 (i+1)) (y+3) =
        some (digitGlyph (digitAt a i))) ∧
      (∀ i : Nat, i < w → cell out (col 2 (i+1)) (y+3) =
        some (digitGlyph (digitAt b i))) ∧
      (∀ u v, ¬ bandWrites y w u v → cell out u v = cell board u v) := by
  obtain ⟨start, prepActions, copied, rfl, copies⟩ :=
    headerCopies_runs board y leftDen rightDen cursor left right leftFresh rightFresh
  have firstMargin : cell (seeded board leftDen rightDen) (-4) (y-3) = none := by
    simpa [copies] using leftMargin
  obtain ⟨mid, firstActions, leftRan, atLeft, leftResult, leftShifted, leftFrame⟩ :=
    track_runs _ 0 y w a accLeft rightDen 0 first firstMargin
  obtain ⟨next, transitActions, wentRight, sameMid, atRight⟩ := horizontalPair_runs east mid
  have atRight' : next.pos = (2,y) := by simpa [atLeft] using atRight
  have rightSide (u : Int) (v : Int) (lane : u%4 = 2) :
      cell next u v = cell (seeded board leftDen rightDen) u v := by
    have off : ¬ InkMultiply.WritesFor spacing 0 y w u v := by
      intro written
      have := track_lane written
      omega
    change next.ink (u,v) = _
    rw [sameMid]
    exact leftFrame u v off
  have evenRight (i : Nat) : col 2 i % 4 = 2 := by
    dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride]
    omega
  have secondReady : InkMultiply.BandReadyFor spacing next 2 y w b accRight leftDen 0 := by
    refine ⟨atRight', ?_, ?_, ?_, ?_, ?_⟩
    · intro i inside
      exact (rightSide _ _ (evenRight i)).trans (second.source i inside)
    · intro i within
      exact (rightSide _ _ (evenRight i)).trans (second.accumulator i within)
    · exact (rightSide _ _ (by decide)).trans second.multiplier
    · exact (rightSide _ _ (by decide)).trans second.incoming
    · intro u v written
      have previous := leftFrame u v (fun old => tracks_disjoint old written)
      change next.ink (u,v) = none
      rw [sameMid]
      exact previous.trans (second.fresh u v written)
  have secondMargin : cell next (-2) (y-3) = none := by
    rw [rightSide _ _ (by decide)]
    simpa [copies] using rightMargin
  obtain ⟨last, secondActions, rightRan, atSecond, rightResult, rightShifted, rightFrame⟩ :=
    track_runs next 2 y w b accRight leftDen 0 secondReady secondMargin
  obtain ⟨back, backActions, wentLeft, sameLast, atBack⟩ := horizontalPair_runs west last
  obtain ⟨out, climbActions, climbed, sameBack, atOut⟩ := climb_runs 7 back
  obtain ⟨backTrace, backAndClimb⟩ := runs_then ⟨backActions,wentLeft⟩ ⟨climbActions,climbed⟩
  obtain ⟨rightTrace, ranRight⟩ := runs_then ⟨secondActions,rightRan⟩ ⟨backTrace,backAndClimb⟩
  obtain ⟨transitTrace, ranTransit⟩ := runs_then ⟨transitActions,wentRight⟩ ⟨rightTrace,ranRight⟩
  obtain ⟨tracksTrace, ranTracks⟩ := runs_then ⟨firstActions,leftRan⟩ ⟨transitTrace,ranTransit⟩
  obtain ⟨actions, complete⟩ := runs_then ⟨prepActions,copied⟩ ⟨tracksTrace,ranTracks⟩
  have ink : out.ink = last.ink := sameBack.trans sameLast
  have sameOut (u v : Int) : cell out u v = cell last u v := by
    change out.ink (u,v) = last.ink (u,v)
    rw [ink]
  have sameNext (u v : Int) : cell next u v = cell mid u v := by
    change next.ink (u,v) = mid.ink (u,v)
    rw [sameMid]
  have leftSide (i : Nat) (v : Int) : cell last (col 0 i) v = cell mid (col 0 i) v := by
    rw [rightFrame _ _ ?_, sameNext]
    intro written
    have lane := track_lane written
    dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at lane
    omega
  refine ⟨out, actions, complete, by simpa [atBack, atSecond] using atOut, ?_, ?_, ?_, ?_, ?_⟩
  · intro i inside
    rw [sameOut, leftSide]
    simpa using leftResult i inside
  · intro i inside
    rw [sameOut]
    simpa using rightResult i inside
  · intro i inside
    rw [sameOut, leftSide]
    exact leftShifted i inside
  · intro i inside
    rw [sameOut]
    exact rightShifted i inside
  · intro u v away
    rw [sameOut, rightFrame _ _ (fun hit => away (.inr (.inl hit))), sameNext,
      leftFrame _ _ (fun hit => away (.inl hit)), copies]
    have notLeft : (u,v) ≠ (0,y+2) := by
      intro equal
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact away (.inr (.inr ⟨.inl rfl,rfl⟩))
    have notRight : (u,v) ≠ (2,y+2) := by
      intro equal
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact away (.inr (.inr ⟨.inr rfl,rfl⟩))
    simp [notLeft, notRight]

def lane (side : Bool) : Int := if side then 2 else 0

private def numerator (input : FractionForm × FractionForm) (side : Bool) : Nat :=
  if side then input.2.num else input.1.num

def denominator (input : FractionForm × FractionForm) (side : Bool) : Nat :=
  if side then input.2.den else input.1.den

private structure PairedRows (board : Board limits) (y : Int) (w : Nat)
    (multiplicand accumulator : Bool → Nat) : Prop where
  source : ∀ side i, i < w → cell board (col (lane side) i) (y-4) =
    some (digitGlyph (digitAt (multiplicand side) i))
  accumulated : ∀ side (i : Nat), i ≤ w → cell board (col (lane side) i) (y-3) =
    if i < w then some (digitGlyph (digitAt (accumulator side) i)) else none

theorem bandWrite_top {y w u v} (written : bandWrites y w u v) : v ≤ y+4 := by
  rcases written with written | written | ⟨_,written⟩
  · obtain ⟨i, _, place⟩ := written
    dsimp [InkMultiply.ColumnSpacing.relayY] at place
    omega
  · obtain ⟨i, _, place⟩ := written
    dsimp [InkMultiply.ColumnSpacing.relayY] at place
    omega
  · omega

theorem display_header (input : FractionForm × FractionForm) (side : Bool) (k : Nat) :
    cell (display input) (lane side) (height k) =
      if k < bands input then some (digitGlyph (digitAt (denominator input side) k)) else none := by
  cases side <;> by_cases inside : k < bands input <;>
    simp (discharger := omega) [cell, InkDecimal.read, display, displayCell, height, lane, denominator, Int.add_emod, inside] <;> (repeat' split <;> try omega <;> try rfl)
  all_goals rfl

private theorem display_empty_carry (input : FractionForm × FractionForm) (side : Bool) (k : Nat)
    (inside : k < bands input) :
    cell (display input) (lane side) (height k-2) = some (digitGlyph 0) := by
  cases side <;> simp (discharger := omega) [cell, InkDecimal.read, display, displayCell, height, lane, Int.sub_eq_add_neg, Int.add_emod] <;> (repeat' split <;> try omega <;> try rfl)
  all_goals rfl

private theorem display_empty_shift (input : FractionForm × FractionForm) (side : Bool) (k : Nat)
    (positive : 0 < k) (inside : k ≤ bands input) :
    cell (display input) (lane side) (height k-4) = some (digitGlyph 0) := by
  cases side <;> simp (discharger := omega) [cell, InkDecimal.read, display, displayCell, height, lane, Int.sub_eq_add_neg, Int.add_emod] <;> (repeat' split <;> try omega <;> try rfl)
  all_goals rfl

private theorem display_at_zero (input : FractionForm × FractionForm) :
    PairedRows (display input) 0 (columns input) (numerator input) (fun _ => 0) := by
  constructor
  · intro side i inside
    have index : ((2+4*(i : Int))/4).toNat = i := by omega
    cases side <;> simp (discharger := omega) [cell, InkDecimal.read, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
      display, displayCell, lane, numerator, Int.add_emod, inside, index] <;> (repeat' split <;> try omega <;> try rfl)
  · intro side i within
    have z : digitAt 0 i = 0 := by apply Fin.ext; simp (discharger := omega) [digitAt, units]
    cases side <;> by_cases inside : i < columns input <;>
      simp (discharger := omega) [cell, InkDecimal.read, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
        display, displayCell, lane, Int.add_emod, inside, z] <;> (repeat' split <;> try omega <;> try rfl)
    all_goals first | rfl | omega

private theorem display_blank_margin (input : FractionForm × FractionForm) (x y : Int)
    (negative : x < 0) : cell (display input) x y = none := by
  simp (discharger := omega) [cell, InkDecimal.read, display, displayCell, show ¬ 0 ≤ x by omega, show x ≠ 0 by omega, show x ≠ 2 by omega]

private theorem display_fresh_band (input : FractionForm × FractionForm) (k : Nat) (u v : Int)
    (inside : k < bands input) (marked : bandWrites (height k) (columns input) u v) :
    cell (display input) u v = none := by
  have westOrScratch (x : Int) (lane : x=0 ∨ x=2)
      (written : InkMultiply.WritesFor spacing x (height k) (columns input) u v) :
      (v = height k+4 ∨ v = height k-1 ∨ v = height k+1) ∨
      (u%2 = 1 ∧ height k-4 ≤ v ∧ v ≤ height k+1) ∨
      (4 ≤ u ∧ (v = height k+2 ∨ v = height k-2 ∨ v = height k+3)) := by
    obtain ⟨i, _, place⟩ := written
    dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, InkMultiply.ColumnSpacing.relayY] at place
    omega
  have shape :
      (v = height k+4 ∨ v = height k-1 ∨ v = height k+1 ∨ v = height k+2) ∨
      (u%2 = 1 ∧ height k-4 ≤ v ∧ v ≤ height k+1) ∨
      (4 ≤ u ∧ (v = height k+2 ∨ v = height k-2 ∨ v = height k+3)) := by
    rcases marked with left | right | copy
    · have := westOrScratch 0 (.inl rfl) left
      omega
    · have := westOrScratch 2 (.inr rfl) right
      omega
    · omega
  have bound := bandWrite_top marked
  have h1 : ¬(v = -4 ∧ 0 ≤ u ∧ u < 4*(columns input : Int) ∧ (u%4 = 0 ∨ u%4 = 2)) := by
    dsimp [height] at shape
    omega
  have h2 : ¬(v = -3 ∧ 0 ≤ u ∧ u < 4*(columns input : Int) ∧ (u%4 = 0 ∨ u%4 = 2)) := by
    dsimp [height] at shape
    omega
  have h3 : ¬((u = 0 ∨ u = 2) ∧ 0 ≤ v+4 ∧ v+4 ≤ 7*(bands input : Int) ∧ (v+4)%7 = 0) := by
    dsimp [height] at *
    omega
  have h4 : ¬((u = 0 ∨ u = 2) ∧ 0 ≤ v+2 ∧ v+2 < 7*(bands input : Int) ∧ (v+2)%7 = 0) := by
    dsimp [height] at *
    omega
  have h5 : ¬((u = 0 ∨ u = 2) ∧ 0 ≤ v ∧ v < 7*(bands input : Int) ∧ v%7 = 0) := by
    dsimp [height] at *
    omega
  have h6 : ¬(u = 0 ∧ v = 7*(bands input : Int)-2) := by
    dsimp [height] at *
    omega
  simp only [cell, InkDecimal.read, display, displayCell, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

private theorem nextAccumulator_blank (input : FractionForm × FractionForm)
    (side : Bool) (k i : Nat) (outside : columns input ≤ i) :
    cell (display input) (col (lane side) i) (height k+4) = none := by
  cases side <;>
    simp (discharger := omega) [cell, InkDecimal.read, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
      display, displayCell, height, lane, Int.add_emod, Nat.not_lt.mpr outside] <;> (repeat' split <;> try omega <;> try rfl)
  all_goals first | rfl | omega

/-- The paired multiplication only uses the two visible lanes, their first
blank sentinel columns and the nearby carry and relay spaces. -/
def OnWorksheet (input : FractionForm × FractionForm) (board : Board limits) : Prop :=
  ∀ u v : Int, -4 ≤ u → u ≤ 4*(columns input : Int)+6 → -4 ≤ v → v ≤ height (bands input)+3 →
    cell board u v = cell (display input) u v

theorem localBandWrites {m k w : Nat} {u v : Int} (inside : k < m)
    (writes : bandWrites (height k) w u v) :
    -4 ≤ u ∧ u ≤ 4*(w : Int)+6 ∧ -4 ≤ v ∧ v ≤ height m+3 := by
  rcases writes with write | write | ⟨x,y⟩
  · obtain ⟨i,_,place⟩ := write
    dsimp [height, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
      InkMultiply.ColumnSpacing.relayY] at place ⊢
    omega
  · obtain ⟨i,_,place⟩ := write
    dsimp [height, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
      InkMultiply.ColumnSpacing.relayY] at place ⊢
    omega
  · unfold height at y ⊢
    omega

private structure PairedState (input : FractionForm × FractionForm) (original board : Board limits)
    (k : Nat) (multiplicand accumulator : Bool → Nat) : Prop where
  cursor : board.pos = (0,height k)
  rows : PairedRows board (height k) (columns input) multiplicand accumulator
  untouched : ∀ u v, (∀ j < k, ¬ bandWrites (height j) (columns input) u v) →
    cell board u v = cell original u v

private theorem seeded_read (board : Board limits) (a b : Digit) (y u v : Int)
    (cursor : board.pos = (0,y)) :
    cell (seeded board a b) u v =
      if (u,v) = (2,y+2) then some (digitGlyph a)
      else if (u,v) = (0,y+2) then some (digitGlyph b)
      else cell board u v := by
  simp [seeded, cell, InkDecimal.read, write, shift, cursor]

private theorem PairedState.superior
    {input original board k a acc} (before : PairedState input original board k a acc)
    (u v : Int) (above : height k-2 ≤ v) : cell board u v = cell original u v := by
  apply before.untouched
  intro j prior written
  have top := bandWrite_top written
  dsimp [height] at *
  omega

theorem bandWrites_negative {y w u v} (negative : u < 0) :
    ¬ bandWrites y w u v := by
  rintro (left | right | copy)
  · obtain ⟨i, _, place⟩ := left
    dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place
    omega
  · obtain ⟨i, _, place⟩ := right
    dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place
    omega
  · omega

private theorem seededReady (input : FractionForm × FractionForm) (original board : Board limits)
    (sheet : OnWorksheet input original)
    (k : Nat) (a acc : Bool → Nat) (inside : k < bands input)
    (before : PairedState input original board k a acc) (side : Bool) :
    InkMultiply.BandReadyFor spacing
      {seeded board (digitAt (denominator input false) k) (digitAt (denominator input true) k)
        with pos := (lane side,height k)}
      (lane side) (height k) (columns input) (a side) (acc side)
      (digitAt (denominator input (!side)) k) 0 := by
  let leftDen := digitAt (denominator input false) k
  let rightDen := digitAt (denominator input true) k
  let paper := seeded board leftDen rightDen
  have copies (u v : Int) := seeded_read board leftDen rightDen (height k) u v before.cursor
  have unseeded (u v : Int) (other : v ≠ height k+2) : cell paper u v = cell board u v := by
    have neq (x : Int) : (u,v) ≠ (x,height k+2) := fun h => other (Prod.mk.inj h).2
    simp only [paper, copies, ite_eq_right (neq 2), ite_eq_right (neq 0)]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i within
    exact (unseeded _ _ (by omega)).trans (before.rows.source side i within)
  · intro i within
    exact (unseeded _ _ (by omega)).trans (before.rows.accumulated side i within)
  · change cell paper (lane side) (height k+spacing.relayY) = _
    cases side <;> simp [paper, copies, lane, leftDen, rightDen, InkMultiply.ColumnSpacing.relayY]
  · exact (unseeded _ _ (by omega)).trans
      ((before.superior _ _ (by omega)).trans
        ((sheet _ _ (by cases side <;> decide) (by cases side <;> simp [lane] <;> omega)
          (by unfold height; omega) (by unfold height; omega)).trans (display_empty_carry input side k inside)))
  · intro u v written
    change cell paper u v = none
    have avoid (x : Int) (margin : x=0 ∨ x=2) : (u,v) ≠ (x,height k+2) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact copy_place_outside_track _ _ _ _ (by cases side <;> decide) margin written
    have current : bandWrites (height k) (columns input) u v := by
      cases side
      · exact .inl written
      · exact .inr (.inl written)
    simp only [paper, copies, ite_eq_right (avoid 2 (.inr rfl)), ite_eq_right (avoid 0 (.inl rfl))]
    rw [before.untouched u v (fun j previous old => bandWrites_disjoint j k _ u v previous old current)]
    obtain ⟨lo,hi,low,high⟩ := localBandWrites inside current
    exact (sheet _ _ lo hi low high).trans (display_fresh_band input k u v inside current)

private theorem on_band (input : FractionForm × FractionForm) (original board : Board limits)
    (sheet : OnWorksheet input original)
    (k : Nat) (a acc : Bool → Nat) (inside : k < bands input)
    (before : PairedState input original board k a acc) :
    sees board (.occupied (offset 0 0)) = true ∧
      ∃ out actions, Procedure.Runs twoProductsBand board (out,true) actions ∧
        PairedState input original out (k+1) (fun side => 10 * a side)
          (fun side => a side * (digitAt (denominator input (!side)) k).val + acc side) := by
  let leftDen := digitAt (denominator input false) k
  let rightDen := digitAt (denominator input true) k
  let w := columns input
  let paper := seeded board leftDen rightDen
  have header (side : Bool) :
      cell board (lane side) (height k) = some (digitGlyph (digitAt (denominator input side) k)) := by
    rw [before.superior _ _ (by omega),sheet _ _ (by cases side <;> decide)
      (by cases side <;> simp [lane] <;> omega) (by unfold height; omega) (by unfold height; omega)]
    simpa [inside] using display_header input side k
  have relayFresh (side : Bool) : cell board (lane side) (height k+2) = none := by
    rw [before.superior _ _ (by omega),sheet _ _ (by cases side <;> decide)
      (by cases side <;> simp [lane] <;> omega) (by unfold height; omega) (by unfold height; omega)]
    exact display_fresh_band input k _ _ inside (.inr (.inr ⟨by cases side <;> decide,rfl⟩))
  have margin (x : Int) (west : -4 ≤ x) (negative : x < 0) : cell board x (height k-3) = none :=
    (before.untouched _ _ (fun _ _ => bandWrites_negative negative)).trans
      ((sheet _ _ west (by omega) (by unfold height; omega) (by unfold height; omega)).trans
        (display_blank_margin input _ _ negative))
  have first : InkMultiply.BandReadyFor spacing paper 0 (height k) w (a false) (acc false) rightDen 0 := by
    have position : paper.pos = (0,height k) := before.cursor
    have same : {paper with pos := (0,height k)} = paper := by
      exact congrArg (fun pos => {paper with pos}) position.symm
    exact same ▸ seededReady input original board sheet k a acc inside before false
  obtain ⟨out, acts, ran, pos, leftOut, rightOut, leftShift, rightShift, frame⟩ :=
    twoProductsBand_runs board (height k) w (a false) (a true) (acc false) (acc true)
      leftDen rightDen before.cursor (header false) (header true)
      (relayFresh false) (relayFresh true) (margin (-4) (by decide) (by decide)) (margin (-2) (by decide) (by decide))
      first (seededReady input original board sheet k a acc inside before true)
  have seen : sees board (.occupied (offset 0 0)) = true := by
    have visible : sample board (offset 0 0) = some (digitGlyph leftDen) := by
      simpa [sample, shift, before.cursor, cell, InkDecimal.read, lane, leftDen] using header false
    simp [sees, visible]
  have nextHeight : height (k+1) = height k+7 := by dsimp [height]; omega
  have sourceY : height (k+1)-4 = height k+3 := by omega
  have accY : height (k+1)-3 = height k+4 := by omega
  refine ⟨seen,out,acts,ran,by simpa [nextHeight] using pos,⟨?_,?_⟩,?_⟩
  · intro side i within
    change cell out (col (lane side) i) (height (k+1)-4) = _
    rw [sourceY]
    cases i with
    | zero =>
      have off : ¬ bandWrites (height k) w (lane side) (height k+3) := by
        rintro (written | written | ⟨_,relay⟩)
        · obtain ⟨i, _, place⟩ := written
          dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, InkMultiply.ColumnSpacing.relayY] at place
          cases side <;> dsimp [lane, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place <;> omega
        · obtain ⟨i, _, place⟩ := written
          dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, InkMultiply.ColumnSpacing.relayY] at place
          cases side <;> dsimp [lane, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place <;> omega
        · omega
      have zero : digitAt (10*a side) 0 = 0 := by
        apply Fin.ext
        simp [digitAt, units]
      simp only [col, InkMultiply.columnXFor, Int.natCast_zero, Int.mul_zero, Int.add_zero]
      rw [frame _ _ off, before.superior _ _ (by omega), zero, ← sourceY,
        sheet _ _ (by cases side <;> decide) (by cases side <;> simp [lane] <;> omega)
          (by unfold height; omega) (by unfold height; omega)]
      exact display_empty_shift input side (k+1) (by omega) (by omega)
    | succ i =>
      rw [digitAt_succ]
      cases side
      · simpa [lane] using leftShift i (by omega)
      · simpa [lane] using rightShift i (by omega)
  · intro side i within
    change cell out (col (lane side) i) (height (k+1)-3) = _
    rw [accY]
    by_cases iSmall : i < w
    · cases side
      · simpa [lane, w, iSmall, rightDen] using leftOut i iSmall
      · simpa [lane, w, iSmall, leftDen] using rightOut i iSmall
    · have off : ¬ bandWrites (height k) w (col (lane side) i) (height k+4) := by
        rintro (written | written | ⟨_,relay⟩)
        · obtain ⟨j, _, place⟩ := written
          dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, InkMultiply.ColumnSpacing.relayY] at place
          cases side <;> dsimp [lane, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place <;> omega
        · obtain ⟨j, _, place⟩ := written
          dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, InkMultiply.ColumnSpacing.relayY] at place
          cases side <;> dsimp [lane, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at place <;> omega
        · omega
      rw [frame _ _ off, before.superior _ _ (by omega), ite_eq_right iSmall,
        sheet _ _ (by cases side <;> simp [lane,col,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride] <;> omega)
          (by cases side <;> simp [lane,col,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride] <;> omega)
          (by unfold height; omega) (by unfold height; omega)]
      exact nextAccumulator_blank input side k i (by omega)
  · intro u v safe
    rw [frame _ _ (safe k (by omega)), before.untouched _ _ (fun j earlier => safe j (by omega))]

theorem denominator_bound (input : FractionForm × FractionForm) (side : Bool) :
    denominator input side < 10 ^ bands input := by
  apply Nat.lt_of_lt_of_le (width_bound (denominator input side))
  apply Nat.pow_le_pow_right (by decide)
  cases side
  · exact Nat.le_max_left (width input.1.den) (width input.2.den)
  · exact Nat.le_max_right (width input.1.den) (width input.2.den)

theorem product_bound (input : FractionForm × FractionForm) (side : Bool) :
    numerator input side * denominator input (!side) < 10 ^ columns input := by
  have lhs : numerator input side < 10 ^ max (width input.1.num) (width input.2.num) := by
    apply Nat.lt_of_lt_of_le (width_bound (numerator input side))
    apply Nat.pow_le_pow_right (by decide)
    cases side
    · exact Nat.le_max_left (width input.1.num) (width input.2.num)
    · exact Nat.le_max_right (width input.1.num) (width input.2.num)
  rw [columns, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt lhs (denominator_bound input (!side))

private theorem terminal_work (input : FractionForm × FractionForm) (u v : Int)
    (heightCase : v = height (bands input)-2 ∨ v = height (bands input)-1) :
    cell (display input) u v =
      if (u,v) = (0,height (bands input)-2) then some (glyph (by decide) (1 : InkFractionOrder.OrderMark))
      else none := by
  have positive : 0 < bands input :=
    Nat.lt_of_lt_of_le (width_pos input.1.den) (Nat.le_max_left _ _)
  dsimp only [cell, InkDecimal.read, display, displayCell, height]
  simp only [Prod.mk.injEq]
  dsimp [height] at heightCase
  have one : ¬(v = -4 ∧ 0 ≤ u ∧ u < 4*(columns input : Int) ∧ (u%4=0 ∨ u%4=2)) := by omega
  have two : ¬(v = -3 ∧ 0 ≤ u ∧ u < 4*(columns input : Int) ∧ (u%4=0 ∨ u%4=2)) := by omega
  have three : ¬((u=0 ∨ u=2) ∧ 0 ≤ v+4 ∧ v+4 ≤ 7*(bands input : Int) ∧ (v+4)%7=0) := by omega
  have four : ¬((u=0 ∨ u=2) ∧ 0 ≤ v+2 ∧ v+2 < 7*(bands input : Int) ∧ (v+2)%7=0) := by omega
  have five : ¬((u=0 ∨ u=2) ∧ 0 ≤ v ∧ v < 7*(bands input : Int) ∧ v%7=0) := by omega
  simp only [ite_eq_right one, ite_eq_right two, ite_eq_right three, ite_eq_right four, ite_eq_right five]

/-- The charged two-product preparation shared by fraction arithmetic. -/
def pairedProducts : Code limits := .sweep (.occupied (offset 0 0)) twoProductsBand .stop

structure ProductRows (input : FractionForm × FractionForm) (board : Board limits) : Prop where
  cursor : board.pos = (0,height (bands input))
  headerEnd : cell board 0 (height (bands input)) = none
  left : ∀ i : Nat, i ≤ columns input → cell board (col 0 i) (height (bands input)-3) =
    if i < columns input then some (digitGlyph (digitAt (input.1.num*input.2.den) i)) else none
  right : ∀ i : Nat, i < columns input → cell board (col 0 i+2) (height (bands input)-3) =
    some (digitGlyph (digitAt (input.2.num*input.1.den) i))
  initialMark : cell board 0 (height (bands input)-2) = some (glyph (by decide) (1 : InkFractionOrder.OrderMark))
  headers : ∀ side j, j < bands input → cell board (lane side) (height j) =
    some (digitGlyph (digitAt (denominator input side) j))
  above : ∀ u v : Int, 0 ≤ u → u ≤ 4*(columns input : Int) →
    height (bands input) < v → v ≤ height (bands input)+3 → cell board u v = none
  work : ∀ i : Nat, i < columns input →
    cell board (col 0 i) (height (bands input)-1) = none ∧
    cell board (col 0 i+1) (height (bands input)-1) = none ∧
    cell board (col 0 i+1) (height (bands input)-2) = none ∧
    cell board (col 0 (i+1)) (height (bands input)-2) = none

theorem pairedProducts_on_worksheet (input : FractionForm × FractionForm) (original : Board limits)
    (cursor : original.pos = (0,0)) (sheet : OnWorksheet input original) :
    ∃ board actions, Procedure.Runs pairedProducts original (board,true) actions ∧
      ProductRows input board ∧ (∀ u v, (∀ j < bands input, ¬ bandWrites (height j) (columns input) u v) →
        cell board u v = cell original u v) := by
  let m := bands input
  let w := columns input
  let cross (side : Bool) := numerator input side * denominator input (!side)
  let inv (k : Nat) (board : Board limits) :=
    ∃ a acc, PairedState input original board k a acc ∧ ∀ side,
      acc side + a side * (denominator input (!side) / 10^k) = cross side
  have step (k : Nat) (inside : k < m) (board : Board limits) (valid : inv k board) :
      sees board (.occupied (offset 0 0)) = true ∧
        ∃ out actions, Procedure.Runs twoProductsBand board (out,true) actions ∧ inv (k+1) out := by
    obtain ⟨a,acc,ready,model⟩ := valid
    obtain ⟨seen,out,actions,ran,next⟩ := on_band input original board sheet k a acc inside ready
    exact ⟨seen,out,actions,ran,_,_,next,fun side =>
      (InkMultiply.arithmetic_step (a side) (acc side) (denominator input (!side)) k).trans (model side)⟩
  have blank (board : Board limits) (ready : inv m board) :
      cell board 0 (height m) = none := by
    obtain ⟨a,acc,state,_⟩ := ready
    rw [state.superior _ _ (by omega),sheet _ _ (by decide) (by omega) (by unfold height; omega) (by dsimp [m]; omega)]
    simpa [m,lane] using display_header input false m
  have halt (board : Board limits) (ready : inv m board) :
      sees board (.occupied (offset 0 0)) = false := by
    obtain ⟨a,acc,state,model⟩ := ready
    have absent := blank board ⟨a,acc,state,model⟩
    have sensor : sample board (offset 0 0) = none := by
      simpa [sample, shift, state.cursor, cell, InkDecimal.read] using absent
    simp [sees, sensor]
  have onSheet (side : Bool) (i : Nat) (within : i ≤ w) (v : Int) (lo : -4 ≤ v) (hi : v ≤ height m+3) :
      cell original (col (lane side) i) v = cell (display input) (col (lane side) i) v := by
    apply sheet _ _ _ _ lo hi
    all_goals cases side <;> simp [col,lane,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride] <;> omega
  have start : inv 0 original := by
    refine ⟨numerator input,fun _ => 0,⟨cursor,⟨?_,?_⟩,fun _ _ _ => rfl⟩,by simp [cross]⟩
    · intro side i inside
      have same := onSheet side i (by omega) (-4) (by decide) (by unfold height; omega)
      simpa [height] using same.trans ((display_at_zero input).source side i inside)
    · intro side i within
      have same := onSheet side i within (-3) (by decide) (by unfold height; omega)
      simpa [height] using same.trans ((display_at_zero input).accumulated side i within)
  obtain ⟨products, front, computed, valid⟩ :=
    sweep_runs (.occupied (offset 0 0)) twoProductsBand inv m step halt original start
  have terminal := blank products valid
  obtain ⟨a,acc,ready,values⟩ := valid
  have result (side : Bool) : acc side = cross side := by
    have within : denominator input (!side) < 10^m := denominator_bound input (!side)
    simpa [Nat.div_eq_of_lt within] using values side
  have left (i : Nat) (inside : i ≤ w) : cell products (col 0 i) (height m-3) =
      if i < w then some (digitGlyph (digitAt (cross false) i)) else none := by
    simpa [lane, result false, w] using ready.rows.accumulated false i inside
  have right (i : Nat) (inside : i < w) :
      cell products (col 0 i+2) (height m-3) = some (digitGlyph (digitAt (cross true) i)) := by
    simpa [lane, col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, Int.add_comm,
      result true, w, inside] using ready.rows.accumulated true i (by omega)
  have same : cell products 0 (height m-2) = some (glyph (by decide) (1 : InkFractionOrder.OrderMark)) := by
    rw [ready.superior _ _ (Int.le_refl _),sheet _ _ (by decide) (by omega) (by unfold height; omega) (by dsimp [m]; omega)]
    simpa [m] using terminal_work input 0 (height m-2) (.inl rfl)
  have work (i : Nat) (inside : i < w) :
      cell products (col 0 i) (height m-1) = none ∧
      cell products (col 0 i+1) (height m-1) = none ∧
      cell products (col 0 i+1) (height m-2) = none ∧
      cell products (col 0 (i+1)) (height m-2) = none := by
    have nonzero : col 0 (i+1) ≠ 0 := by
      dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride]
      omega
    constructor
    · rw [ready.superior _ _ (by omega),(show cell original (col 0 i) (height m-1) = cell (display input) (col 0 i) (height m-1) by
        simpa [lane] using onSheet false i (by omega) (height m-1) (by unfold height; omega) (by dsimp [m]; omega))]
      simpa [m, show height (bands input)-1 ≠ height (bands input)-2 by omega] using
        terminal_work input (col 0 i) (height m-1) (.inr rfl)
    · refine ⟨?_,?_,?_⟩
      · rw [ready.superior _ _ (by omega),sheet _ _ (by simp [col,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride] <;> omega)
          (by simp [col,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride]; omega)
          (by unfold height; omega) (by dsimp [m]; omega)]
        simpa [m, show height (bands input)-1 ≠ height (bands input)-2 by omega] using
          terminal_work input (col 0 i+1) (height m-1) (.inr rfl)
      · rw [ready.superior _ _ (Int.le_refl _),sheet _ _ (by simp [col,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride] <;> omega)
          (by simp [col,InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride]; omega)
          (by unfold height; omega) (by dsimp [m]; omega)]
        have written := terminal_work input (col 0 i+1) (height m-2) (.inl rfl)
        exact written.trans (ite_eq_right (fun eq => by
          have q := (Prod.mk.inj eq).1
          dsimp [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] at q
          omega))
      rw [ready.superior _ _ (Int.le_refl _),(show cell original (col 0 (i+1)) (height m-2) = cell (display input) (col 0 (i+1)) (height m-2) by
        simpa [lane] using onSheet false (i+1) (by omega) (height m-2) (by unfold height; omega) (by dsimp [m]; omega))]
      have written := terminal_work input (col 0 (i+1)) (height m-2) (.inl rfl)
      exact written.trans (ite_eq_right (fun eq => nonzero (Prod.mk.inj eq).1))
  refine ⟨products,front,computed,⟨ready.cursor,terminal,left,right,same,?_,?_,work⟩,ready.untouched⟩
  · intro side j within
    rw [ready.untouched _ _ ?_]
    · rw [sheet _ _ (by cases side <;> decide) (by cases side <;> simp [lane] <;> omega)
        (by unfold height; omega) (by unfold height; omega)]
      simpa [within] using display_header input side j
    · intro k _ written
      rcases written with left | right | ⟨_,copy⟩
      · obtain ⟨i, _, place⟩ := left
        dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
          InkMultiply.ColumnSpacing.relayY, height] at place
        cases side <;> dsimp [lane] at place <;> omega
      · obtain ⟨i, _, place⟩ := right
        dsimp [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
          InkMultiply.ColumnSpacing.relayY, height] at place
        cases side <;> dsimp [lane] at place <;> omega
      · dsimp [height] at copy
        omega
  · intro u v west east above upper
    have above' : height m < v := above
    rw [ready.superior _ _ (by omega),sheet _ _ (by omega) (by omega) (by unfold height at above; omega) upper]
    have beyond : 7*(bands input : Int) < v := above
    simp [cell, InkDecimal.read, display, displayCell,
      show v ≠ -4 by omega, show v ≠ -3 by omega,
    show ¬ v+4 ≤ 7*(bands input : Int) by omega,
    show ¬ v+2 < 7*(bands input : Int) by omega,
    show ¬ v < 7*(bands input : Int) by omega,
    show v ≠ 7*(bands input : Int)-2 by omega]

theorem pairedProducts_runs (input : FractionForm × FractionForm) :
    ∃ board actions, Procedure.Runs pairedProducts (display input) (board,true) actions ∧
      ProductRows input board := by
  obtain ⟨board,actions,ran,rows,_⟩ := pairedProducts_on_worksheet input (display input) rfl
    (fun _ _ _ _ _ _ => rfl)
  exact ⟨board,actions,ran,rows⟩

theorem solves_with_products_on_worksheet (input : FractionForm × FractionForm)
    (original : Board limits) (cursor : original.pos = (0,0))
    (sheet : OnWorksheet input original) :
    ∃ out actions answer, Procedure.Runs program original (out,true) actions ∧
      readout out = some answer ∧ compareFractionCorrect input answer ∧
      ∃ products front, Procedure.Runs (.sweep (.occupied (offset 0 0)) twoProductsBand .stop)
        original (products,true) front ∧ products.pos = (0,height (bands input)) ∧
        cell products 0 (height (bands input)-3) =
          some (digitGlyph (units (input.1.num*input.2.den))) ∧
        cell products 2 (height (bands input)-3) =
          some (digitGlyph (units (input.2.num*input.1.den))) ∧
        cell products 1 (height (bands input)-1) = none ∧
        cell products 0 (height (bands input)-1) = none := by
  let m := bands input
  let w := columns input
  let cross (side : Bool) := numerator input side * denominator input (!side)
  obtain ⟨products,front,computed,rows,_⟩ := pairedProducts_on_worksheet input original cursor sheet
  obtain ⟨cursor,terminal,left,right,same,_,_,work⟩ := rows
  obtain ⟨out, tail, order, compared, atEnd, mark, ordered, frame⟩ :=
    InkFractionOrder.compareRows_to_sentinel products 0 (height m) w (cross false) (cross true)
      cursor left right same work
  obtain ⟨actions, complete⟩ := runs_then ⟨front,computed⟩ ⟨tail,compared⟩
  refine ⟨out,actions,InkFractionOrder.decode order,complete,?_,?_,?_⟩
  · have wp : 0 < w := by
      have := width_pos input.1.num
      have := Nat.le_max_left (width input.1.num) (width input.2.num)
      dsimp [w,columns]
      omega
    have mp : 0 < m := Nat.lt_of_lt_of_le (width_pos input.1.den) (Nat.le_max_left _ _)
    have guarded : cell out 0 (height m) = none :=
      (frame _ _ (by omega) (by omega)).trans terminal
    have atMark : sample out InkFractionOrder.currentOrder = some (glyph (by decide) order) := by
      simpa [sample, shift, atEnd, InkDecimal.read, Int.sub_eq_add_neg] using mark
    have valid : (glyph (by decide) order : Glyph limits).val < 3 := order.isLt
    have atWidth : out.pos.1 = 4*(w : Int) := by
      simpa [InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] using congrArg Prod.fst atEnd
    have atHeight : out.pos.2 = height m := congrArg Prod.snd atEnd
    have openWidth : 0 < 4*(w : Int) := by omega
    have openHeight : 0 < height m := by unfold height; omega
    have clear : out.ink (0,7*(m : Int)) = none := guarded
    have highEnough : 0 < 7*(m : Int) := openHeight
    simp [readout, guard, bind, Option.bind, pure, atWidth, atHeight, atMark,
      InkDecimal.read, height, openWidth, highEnough, clear, glyph]
  · rw [Nat.mod_eq_of_lt (product_bound input false), Nat.mod_eq_of_lt (product_bound input true)] at ordered
    unfold compareFractionCorrect compareCorrect
    change match InkFractionOrder.decode order with
      | .lt => cross false < cross true
      | .eq => cross false = cross true
      | .gt => cross true < cross false
    cases h : InkFractionOrder.decode order with
    | lt => exact Nat.compare_eq_lt.mp (ordered.symm.trans h)
    | eq => exact Nat.compare_eq_eq.mp (ordered.symm.trans h)
    | gt => exact Nat.compare_eq_gt.mp (ordered.symm.trans h)
  · have positive : 0 < w := by
      have := width_pos input.1.num
      have := Nat.le_max_left (width input.1.num) (width input.2.num)
      dsimp [w,columns]
      omega
    refine ⟨products,front,computed,cursor,?_,?_,?_,?_⟩
    · simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride, show 0 < columns input from positive,
        cross, numerator, denominator, InkMultiply.digitAt_zero] using left 0
    · simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride,
        cross, numerator, denominator, InkMultiply.digitAt_zero] using right 0 positive
    · simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] using (work 0 positive).2.1
    · simpa [col, InkMultiply.columnXFor, InkMultiply.ColumnSpacing.stride] using (work 0 positive).1

theorem solves_with_products (input : FractionForm × FractionForm) :
    ∃ out actions answer, Procedure.Runs program (display input) (out,true) actions ∧
      readout out = some answer ∧ compareFractionCorrect input answer ∧
      ∃ products front, Procedure.Runs (.sweep (.occupied (offset 0 0)) twoProductsBand .stop)
        (display input) (products,true) front ∧ products.pos = (0,height (bands input)) ∧
        cell products 0 (height (bands input)-3) =
          some (digitGlyph (units (input.1.num*input.2.den))) ∧
        cell products 2 (height (bands input)-3) =
          some (digitGlyph (units (input.2.num*input.1.den))) ∧
        cell products 1 (height (bands input)-1) = none ∧
        cell products 0 (height (bands input)-1) = none := by
  exact solves_with_products_on_worksheet input (display input) rfl (fun _ _ _ _ _ _ => rfl)

theorem solves_compareFraction (input : FractionForm × FractionForm) :
    ∃ out actions answer, Procedure.Runs program (display input) (out,true) actions ∧
      readout out = some answer ∧ compareFractionCorrect input answer := by
  obtain ⟨out, actions, answer, ran, read, correct, _⟩ := solves_with_products input
  exact ⟨out,actions,answer,ran,read,correct⟩

end Grade4.InkFractionCompare
