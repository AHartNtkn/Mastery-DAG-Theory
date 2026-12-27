import InkExprSyntax

/-! Visible motion between postorder worksheet tokens. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south along)
open InkGcd (seq scan)
open InkReduction (stampAt)

abbrev instruction := offset 0 0
abbrev gap : Glyph limits := 16
abbrev terminator : Glyph limits := 15
abbrev donePort := offset 0 (-1)
abbrev poppedPort := offset 0 (-2)

def slide (step : UnitStep) (port : Offset limits) : Code limits :=
  .sweep (.isGlyph port gap) (.move step .stop) .stop

def strideScan (port : Offset limits) (step : UnitStep) (stride : Nat) : Code limits :=
  .sweep (.occupied port) (walkBy step stride) .stop

def nextToken : Code limits :=
  seq [walkBy east 1, slide east instruction]

def previousToken : Code limits :=
  seq [walkBy west 1, slide west instruction]

def seekLive : Code limits :=
  append previousToken (.sweep (.occupied poppedPort) previousToken .stop)

def seekPending : Code limits :=
  .sweep (.occupied donePort) nextToken .stop

def retire : Code limits := stampAt poppedPort 1
def finish : Code limits := stampAt donePort 1

/-- The immutable horizontal track consists of token cells, with marked gaps
between successive tokens and a visible ending cell. -/
structure Rail (board : Board limits) (width : Nat) (tokens : List Token) : Prop where
  token : ∀ i ≤ tokens.length, board.ink (anchor width i, 0) =
    if i = tokens.length then some terminator else tokens[i]?.map tokenGlyph
  gapCell : ∀ i < tokens.length, ∀ dx : Int, 0 < dx → dx < pitch width →
    board.ink (anchor width i + dx, 0) = some gap

theorem pitch_pos (width : Nat) : 0 < pitch width := by simp [pitch]; omega

theorem anchor_strict (width : Nat) {i j : Nat} (prior : i < j) :
    anchor width i < anchor width j := by
  exact Int.mul_lt_mul_of_pos_left (by omega) (pitch_pos width)

theorem anchor_succ (width i : Nat) :
    anchor width (i+1) = anchor width i + pitch width := by
  simp [anchor, Int.mul_add]

theorem anchor_coordinate (width i : Nat) (dx : Int) (lower : 0 ≤ dx)
    (upper : dx < pitch width) :
    0 ≤ anchor width i + dx ∧
    ((anchor width i + dx) / pitch width).toNat = i ∧
    (anchor width i + dx) % pitch width = dx := by
  have positive := pitch_pos width
  have nonnegative : 0 ≤ anchor width i := Int.mul_nonneg (by omega : 0 ≤ pitch width)
    (Int.natCast_nonneg _)
  have divide : (anchor width i + dx) / pitch width = (i : Int) := by
    rw [anchor, Int.mul_comm, Int.add_comm, Int.add_mul_ediv_right _ _ (by omega : pitch width ≠ 0),
      Int.ediv_eq_zero_of_lt lower upper, Int.zero_add]
  refine ⟨by omega, by simp [divide], ?_⟩
  rw [anchor, Int.mul_comm, Int.add_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt lower upper]

theorem display_rail (width : Nat) (tokens : List Token) :
    Rail (displayTokens width tokens) width tokens := by
  constructor
  · intro i within
    have h := anchor_coordinate width i 0 (by decide) (pitch_pos width)
    simp only [Int.add_zero] at h
    simp [displayTokens, Int.not_lt.mpr h.1, h.2.1, h.2.2]
  · intro i hi dx lo up
    obtain ⟨xNonneg, block, cell⟩ := anchor_coordinate width i dx (by omega) up
    simp [displayTokens, xNonneg, block, cell, hi, show dx ≠ 0 by omega]

theorem Rail.congr {board output : Board limits} {width : Nat} {tokens : List Token}
    (rail : Rail board width tokens) (same : ∀ x, output.ink (x,0) = board.ink (x,0)) :
    Rail output width tokens :=
  ⟨fun i hi => (same _).trans (rail.token i hi),
    fun i hi dx lo up => (same _).trans (rail.gapCell i hi dx lo up)⟩

private theorem token_not_gap (t : Token) : tokenGlyph t ≠ gap := by
  cases t with
  | literal _ => change (10 : Glyph limits) ≠ 16; decide
  | operator k => cases k <;> decide

theorem Rail.anchor_no_gap {board : Board limits} {width : Nat} {tokens : List Token}
    (rail : Rail board width tokens) (i : Nat) (within : i ≤ tokens.length) :
    board.ink (anchor width i,0) ≠ some gap := by
  rw [rail.token i within]
  by_cases last : i = tokens.length
  · simp [last, show terminator ≠ gap by decide]
  · have inside : i < tokens.length := by omega
    simp [last, List.getElem?_eq_getElem inside, token_not_gap]

theorem nextToken_runs {input : Board limits} {width i : Nat} {tokens : List Token}
    (rail : Rail input width tokens) (inside : i < tokens.length)
    (cursor : input.pos = (anchor width i, 0)) :
    ∃ output actions, Runs nextToken input (output,true) actions ∧
      output.pos = (anchor width (i+1),0) ∧ output.ink = input.ink := by
  obtain ⟨middle, head, leading, same, moved⟩ := InkDivide.walkBy_runs east 1 input
  have start : middle.pos = (anchor width i+1,0) := by simp [moved, cursor, shift]
  let count := (pitch width-1).toNat
  have period := pitch_pos width
  have casts : (count : Int) = pitch width-1 := by dsimp [count]; omega
  have seen (j : Nat) (within : j ≤ count) :
      sees {middle with pos := along middle.pos east j} (.isGlyph instruction gap) =
        decide (j < count) := by
    have sampleEq : sample {middle with pos := along middle.pos east j} instruction =
        input.ink (anchor width i+(1+(j : Int)),0) := by
      simp [sample, start, same, along, shift, Int.add_assoc]
    rw [sees, sampleEq]
    by_cases before : j < count
    · rw [rail.gapCell i inside _ (by omega) (by omega)]
      simp [before]
    · have endPos : 1+(j : Int) = pitch width := by omega
      rw [endPos, ← anchor_succ]
      have different := rail.anchor_no_gap (i+1) (by omega)
      simp [before, different]
  obtain ⟨output, tail, trailing, ink, atEnd⟩ := InkDivide.scan_runs _ east middle count seen
  obtain ⟨actions, ran⟩ := runs_then ⟨head,leading⟩ ⟨tail,trailing⟩
  exact ⟨output, actions, ran, by
    simp [atEnd, start, along, shift, anchor_succ, casts] <;> omega, ink.trans same⟩

theorem previousToken_runs {input : Board limits} {width i : Nat} {tokens : List Token}
    (rail : Rail input width tokens) (inside : i < tokens.length)
    (cursor : input.pos = (anchor width (i+1),0)) :
    ∃ output actions, Runs previousToken input (output,true) actions ∧
      output.pos = (anchor width i,0) ∧ output.ink = input.ink := by
  obtain ⟨middle, head, leading, same, moved⟩ := InkDivide.walkBy_runs west 1 input
  have start : middle.pos = (anchor width i + (pitch width-1),0) := by
    simp [moved, cursor, shift, anchor_succ] <;> omega
  let count := (pitch width-1).toNat
  have period := pitch_pos width
  have casts : (count : Int) = pitch width-1 := by dsimp [count]; omega
  have seen (j : Nat) (within : j ≤ count) :
      sees {middle with pos := along middle.pos west j} (.isGlyph instruction gap) =
        decide (j < count) := by
    have sampleEq : sample {middle with pos := along middle.pos west j} instruction =
        input.ink (anchor width i+(pitch width-1-(j : Int)),0) := by
      simp [sample, start, same, along, shift, Int.sub_eq_add_neg, Int.add_assoc]
    rw [sees, sampleEq]
    by_cases before : j < count
    · rw [rail.gapCell i inside _ (by omega) (by omega)]
      simp [before]
    · have endPos : pitch width-1-(j : Int) = 0 := by omega
      rw [endPos, Int.add_zero]
      have different := rail.anchor_no_gap i (by omega)
      simp [before, different]
  obtain ⟨output, tail, trailing, ink, atEnd⟩ := InkDivide.scan_runs _ west middle count seen
  obtain ⟨actions, ran⟩ := runs_then ⟨head,leading⟩ ⟨tail,trailing⟩
  exact ⟨output, actions, ran, by
    simp [atEnd, start, along, shift, casts] <;> omega, ink.trans same⟩

/-- A glyph-gapped track can skip any completed prefix of the pending suffix. -/
theorem seekPending_runs {input : Board limits} {width first last : Nat}
    {tokens : List Token} (rail : Rail input width tokens)
    (interval : first ≤ last) (bound : last ≤ tokens.length)
    (cursor : input.pos = (anchor width first,0))
    (marked : ∀ i, first ≤ i → i ≤ last →
      (input.ink (anchor width i,-1)).isSome = decide (i < last)) :
    ∃ output actions, Runs seekPending input (output,true) actions ∧
      output.pos = (anchor width last,0) ∧ output.ink = input.ink := by
  generalize eq : last-first = steps
  induction steps generalizing input first with
  | zero =>
    have same : first = last := by omega
    subst first
    have off : sees input (.occupied donePort) = false := by
      simpa [sees, sample, cursor, shift] using marked last (by omega) (by omega)
    obtain ⟨actions, ran⟩ := InkDivide.repeat_stop _ nextToken input off
    exact ⟨input,actions,ran,cursor,rfl⟩
  | succ steps ih =>
    have before : first < last := by omega
    have on : sees input (.occupied donePort) = true := by
      simpa [sees, sample, cursor, shift, before] using marked first (by omega) (by omega)
    obtain ⟨middle, front, moved, atNext, ink⟩ := nextToken_runs rail (by omega) cursor
    obtain ⟨output, tail, searched, atEnd, same⟩ := ih
      (input := middle) (first := first+1)
      (rail.congr (fun x => congrFun ink (x,0))) (by omega) atNext
      (fun i after within => by rw [ink]; exact marked i (by omega) within) (by omega)
    obtain ⟨actions, ran⟩ := InkDivide.repeat_step _ _ on ⟨front,moved⟩ ⟨tail,searched⟩
    exact ⟨output,actions,ran,atEnd,same.trans ink⟩

private theorem scanPopped_runs {input : Board limits} {width first last : Nat}
    {tokens : List Token} (rail : Rail input width tokens)
    (interval : last ≤ first) (bound : first ≤ tokens.length)
    (cursor : input.pos = (anchor width first,0))
    (marked : ∀ i, last ≤ i → i ≤ first →
      (input.ink (anchor width i,-2)).isSome = decide (last < i)) :
    ∃ output actions,
      Runs (.sweep (.occupied poppedPort) previousToken .stop) input (output,true) actions ∧
      output.pos = (anchor width last,0) ∧ output.ink = input.ink := by
  generalize eq : first-last = steps
  induction steps generalizing input first with
  | zero =>
    have same : first = last := by omega
    subst first
    have off : sees input (.occupied poppedPort) = false := by
      simpa [sees, sample, cursor, shift] using marked last (by omega) (by omega)
    obtain ⟨actions, ran⟩ := InkDivide.repeat_stop _ previousToken input off
    exact ⟨input,actions,ran,cursor,rfl⟩
  | succ steps ih =>
    have before : last < first := by omega
    have on : sees input (.occupied poppedPort) = true := by
      simpa [sees, sample, cursor, shift, before] using marked first (by omega) (by omega)
    let prior := first-1
    have priorSucc : prior+1 = first := by dsimp [prior]; omega
    obtain ⟨middle, front, moved, atPrior, ink⟩ :=
      previousToken_runs rail (i := prior) (by omega) (by rwa [priorSucc])
    obtain ⟨output, tail, searched, atEnd, same⟩ := ih
      (input := middle) (first := prior) (rail.congr (fun x => congrFun ink (x,0)))
      (by omega) (by omega) atPrior
      (fun i after within => by rw [ink]; exact marked i after (by omega)) (by omega)
    obtain ⟨actions, ran⟩ := InkDivide.repeat_step _ _ on ⟨front,moved⟩ ⟨tail,searched⟩
    exact ⟨output,actions,ran,atEnd,same.trans ink⟩

theorem seekLive_runs {input : Board limits} {width first last : Nat}
    {tokens : List Token} (rail : Rail input width tokens)
    (interval : last < first) (bound : first ≤ tokens.length)
    (cursor : input.pos = (anchor width first,0))
    (marked : ∀ i, last ≤ i → i < first →
      (input.ink (anchor width i,-2)).isSome = decide (last < i)) :
    ∃ output actions, Runs seekLive input (output,true) actions ∧
      output.pos = (anchor width last,0) ∧ output.ink = input.ink := by
  let prior := first-1
  have priorSucc : prior+1 = first := by dsimp [prior]; omega
  obtain ⟨middle, front, moved, atPrior, ink⟩ :=
    previousToken_runs rail (i := prior) (by omega) (by rwa [priorSucc])
  obtain ⟨output, tail, searched, atEnd, same⟩ := scanPopped_runs (first := prior) (last := last)
    (rail.congr (fun x => congrFun ink (x,0))) (by omega) (by omega) atPrior
    (fun i after within => by rw [ink]; exact marked i after (by omega))
  obtain ⟨actions, ran⟩ := runs_then ⟨front,moved⟩ ⟨tail,searched⟩
  exact ⟨output,actions,ran,atEnd,same.trans ink⟩

theorem display_literal_cell (width i place : Nat) (tokens : List Token) (n : Nat)
    (literal : tokens[i]? = some (.literal n)) (belowPitch : (place : Int) < pitch width) :
    (displayTokens width tokens).ink (anchor width i+(place : Int),2) =
      if place < width then some (digitGlyph (InkMultiply.digitAt n place)) else none := by
  obtain ⟨nonnegative, index, atPlace⟩ :=
    anchor_coordinate width i (place : Int) (by omega) belowPitch
  simp [displayTokens, Int.not_lt.mpr nonnegative, index, atPlace, literal]

theorem anchor_separate (width : Nat) {i j : Nat} (before : i < j) :
    anchor width i + pitch width ≤ anchor width j := by
  rw [← anchor_succ]
  by_cases immediate : i+1 = j
  · rw [immediate]
    exact Int.le_refl _
  · exact Int.le_of_lt (anchor_strict width (by omega))

theorem marker_display (width i : Nat) (tokens : List Token) :
    (displayTokens width tokens).ink (anchor width i,1) =
      if i < tokens.length then some 17 else none := by
  obtain ⟨lo, index, column⟩ := anchor_coordinate width i 0 (by omega) (pitch_pos width)
  simp only [Int.add_zero] at lo index column
  by_cases inside : i < tokens.length
  · simp [displayTokens, Int.not_lt.mpr lo, index, column, inside]
  · simp [displayTokens, Int.not_lt.mpr lo, index, column, inside]

theorem beforeValue_display (width i : Nat) (tokens : List Token) :
    (displayTokens width tokens).ink (anchor width i-1,2) = none := by
  cases i with
  | zero => simp [anchor, displayTokens]
  | succ i =>
    have p := pitch_pos width
    have h : 0 ≤ pitch width-1 := by omega
    obtain ⟨lo, index, col⟩ := anchor_coordinate width i (pitch width-1) h (by omega)
    have site : anchor width (i+1)-1 = anchor width i+(pitch width-1) := by
      rw [anchor_succ]
      omega
    have noDigit : ¬ pitch width-1 < (width : Int) := by unfold pitch; omega
    simp [site, displayTokens, Int.not_lt.mpr lo, col, noDigit]

end Grade4.InkExpr
