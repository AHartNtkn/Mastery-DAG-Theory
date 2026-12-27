import InkExprAddSubtract
import InkExprFerryProof

/-! Charged single-digit writes into expression arithmetic and result rows. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkReduction (stampAt stampAt_runs scanEast_runs scanWest_runs)

private theorem depositRow_runs (board : Board limits) (x dy : Int) (digit : Digit)
    (port before : Offset limits) (portShape : port.val = (0,dy))
    (beforeShape : before.val = (-1,dy))
    (n : Nat) (pos : board.pos = (x,0))
    (filled : ∀ i ≤ n, (board.ink (x+(i : Int), 20+dy)).isSome = decide (i < n))
    (boundary : board.ink (x-1,20+dy) = none) :
    ∃ output actions,
      Runs (seq [walkBy north 20, scan port east, stampAt port digit,
        scan before west, walkBy south 20]) board (output,true) actions ∧
      output.pos = (x,0) ∧
      (∀ p, output.ink p =
        if p = (x+(n : Int),20+dy) then some (digitGlyph digit) else board.ink p) := by
  let level : Int := 20
  obtain ⟨atRow, upActions, climbed, upInk, upPos⟩ := InkDivide.walkBy_runs north 20 board
  have atLevel : atRow.pos = (x,level) := by
    simp [upPos, pos, shift, level]
  have eastTrack (u : Int) (lo : x ≤ u) (hi : u ≤ x+(n : Int)) :
      (atRow.ink (u+port.val.1,level+port.val.2)).isSome = decide (u < x+(n : Int)) := by
    let i := (u-x).toNat
    have coordinate : x+(i : Int) = u := by dsimp [i]; omega
    have within : i ≤ n := by omega
    have test : i < n ↔ u < x+(n : Int) := by omega
    simpa [upInk, portShape, coordinate, level, test] using filled i within
  obtain ⟨blank, eastActions, eastward, atBlank, eastInk⟩ :=
    scanEast_runs atRow x level (x+(n : Int)) port atLevel (by omega) eastTrack
  have target : shift blank.pos port.val = (x+(n : Int),level+dy) := by
    simp [shift, atBlank, portShape]
  have fresh : sample blank port = none := by
    simpa [sample, target, eastInk, upInk, level] using filled n (by omega)
  obtain ⟨markActions, marked⟩ := stampAt_runs blank port digit fresh
  let written := write blank port (digitGlyph digit)
  have ink (p : Site) :
      written.ink p = if p = (x+(n : Int),level+dy) then some (digitGlyph digit) else board.ink p := by
    simp [written, write, target, eastInk, upInk]
  have westTrack (u : Int) (lo : x ≤ u) (hi : u ≤ x+(n : Int)) :
      (written.ink (u+before.val.1,level+before.val.2)).isSome = decide (x < u) := by
    rw [beforeShape, ink]
    have outside : (u + -1, level+dy) ≠ (x+(n : Int),level+dy) := by
      intro point
      have eq := congrArg Prod.fst point
      dsimp at eq
      omega
    rw [ite_eq_right outside]
    by_cases atLeft : u = x
    · subst u
      simpa [level, Int.sub_eq_add_neg] using boundary
    · let i := (u-x-1).toNat
      have coordinate : x+(i : Int) = u + -1 := by dsimp [i]; omega
      have inside : i < n := by omega
      have passed : x < u := by omega
      simpa [coordinate, level, inside, passed] using filled i (by omega)
  obtain ⟨atStart, westActions, westward, startPos, westInk⟩ :=
    scanWest_runs written (x+(n : Int)) level x before atBlank (by omega) westTrack
  obtain ⟨output, downActions, descended, downInk, downPos⟩ :=
    InkDivide.walkBy_runs south 20 atStart
  obtain ⟨actions, ran⟩ := runs_then ⟨upActions,climbed⟩ (runs_then ⟨eastActions,eastward⟩
    (runs_then ⟨markActions,marked⟩ (runs_then ⟨westActions,westward⟩ ⟨downActions,descended⟩)))
  exact ⟨output,actions,ran,by simp [downPos, startPos, shift, level],
    fun p => by rw [downInk, westInk]; exact ink p⟩

def addendHeight (left subtract : Bool) : Int := if left then 20 else if subtract then 18 else 21

theorem depositAddend_runs (board : Board limits) (x : Int)
    (left subtract : Bool) (digit : Digit) (n : Nat) (pos : board.pos = (x,0))
    (filled : ∀ i ≤ n, (board.ink (x+(i : Int),addendHeight left subtract)).isSome = decide (i < n))
    (boundary : board.ink (x-1, addendHeight left subtract) = none) :
    ∃ output actions, Runs (depositAddend left subtract digit) board (output,true) actions ∧
      output.pos = (x,0) ∧
      ∀ p, output.ink p =
        if p = (x+(n : Int), addendHeight left subtract) then some (digitGlyph digit) else board.ink p := by
  cases left <;> cases subtract
  · simpa [depositAddend, addendHeight] using
      depositRow_runs board x 1 digit (offset 0 1) (offset (-1) 1)
        rfl rfl n pos filled boundary
  · simpa [depositAddend, addendHeight] using
      depositRow_runs board x (-2) digit (offset 0 (-2)) (offset (-1) (-2))
        rfl rfl n pos filled boundary
  · simpa [depositAddend, addendHeight] using
      depositRow_runs board x 0 digit (offset 0 0) (offset (-1) 0)
        rfl rfl n pos filled boundary
  · simpa [depositAddend, addendHeight] using
      depositRow_runs board x 0 digit (offset 0 0) (offset (-1) 0)
        rfl rfl n pos filled boundary

theorem writeResult_runs (board : Board limits) (width token n : Nat) (tokens : List Token)
    (rail : Rail board width tokens) (inside : token < tokens.length)
    (distance : (n : Int) < pitch width) (digit : Digit)
    (pos : board.pos = (anchor width token,0))
    (filled : ∀ i ≤ n, (board.ink (anchor width token+(i : Int),2)).isSome = decide (i < n)) :
    ∃ output actions, Runs (writeResult digit) board (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      ∀ p, output.ink p =
        if p = (anchor width token+(n : Int),2) then some (digitGlyph digit) else board.ink p := by
  let x := anchor width token
  obtain ⟨atRow, head, climbed, upInk, upPos⟩ := InkDivide.walkBy_runs north 2 board
  have atLevel : atRow.pos = (x,2) := by simp [upPos, pos, shift, x]
  have eastTrack (u : Int) (lo : x ≤ u) (hi : u ≤ x+(n : Int)) :
      (atRow.ink (u+valuePort.val.1,2+valuePort.val.2)).isSome = decide (u < x+(n : Int)) := by
    let i := (u-x).toNat
    have coordinate : x+(i : Int) = u := by dsimp [i]; omega
    have within : i ≤ n := by omega
    have test : i < n ↔ u < x+(n : Int) := by omega
    simpa [upInk, valuePort, show anchor width token+(i : Int) = u from coordinate, test] using filled i within
  obtain ⟨blank, front, eastward, atBlank, eastInk⟩ :=
    scanEast_runs atRow x 2 (x+(n : Int)) valuePort atLevel (by omega) eastTrack
  have fresh : sample blank valuePort = none := by
    simpa [sample, atBlank, shift, eastInk, upInk, x] using filled n (by omega)
  obtain ⟨medial, marked⟩ := stampAt_runs blank valuePort digit fresh
  let written := write blank valuePort (digitGlyph digit)
  have writtenInk (p : Site) :
      written.ink p = if p = (x+(n : Int),2) then some (digitGlyph digit) else board.ink p := by
    simp [written, write, atBlank, shift, eastInk, upInk]
  have retained : Rail written width tokens := rail.congr (fun u => by
    rw [writtenInk, ite_eq_right (by intro same; have bad := congrArg Prod.snd same; dsimp at bad; omega)])
  obtain ⟨output, tail, returned, atEnd, same⟩ :=
    toAnchor_runs retained inside distance (show written.pos = (x+(n : Int),2) from atBlank)
  obtain ⟨actions, ran⟩ := runs_then ⟨head,climbed⟩
    (runs_then ⟨front,eastward⟩ (runs_then ⟨medial,marked⟩ ⟨tail,returned⟩))
  exact ⟨output,actions,ran,atEnd,fun p => by rw [same]; exact writtenInk p⟩

end Grade4.InkExpr
