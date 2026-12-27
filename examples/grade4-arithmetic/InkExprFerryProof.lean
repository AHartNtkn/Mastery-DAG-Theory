import InkExprFerry

/-! The expression operand ferry visits each source digit exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkReduction (forDigits_indexed_runs stampAt_runs)

structure Source (board : Board limits) (width source pending : Nat)
    (tokens : List Token) (digits : List Digit) (copied : Nat) : Prop where
  rail : Rail board width tokens
  done : ∀ i, source ≤ i → i ≤ pending →
    (board.ink (anchor width i,-1)).isSome = decide (i < pending)
  popped : ∀ i, source ≤ i → i < pending →
    (board.ink (anchor width i,-2)).isSome = decide (source < i)
  value : ∀ i ≤ digits.length,
    board.ink (anchor width source+(i : Int),2) = digits[i]?.map digitGlyph
  progress : ∀ i ≤ digits.length,
    (board.ink (anchor width source+(i : Int),3)).isSome = decide (i < copied)

theorem Source.congr {input output : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit} {copied : Nat}
    (h : Source input width source pending tokens digits copied)
    (same : ∀ site : Site, -2 ≤ site.2 → site.2 ≤ 3 → output.ink site = input.ink site) :
    Source output width source pending tokens digits copied := by
  refine ⟨h.rail.congr (fun x => same (x,0) (by dsimp; omega) (by dsimp; omega)), ?_, ?_, ?_, ?_⟩
  · intro i lo hi
    rw [same _ (by dsimp; omega) (by dsimp; omega)]
    exact h.done i lo hi
  · intro i lo hi
    rw [same _ (by dsimp; omega) (by dsimp; omega)]
    exact h.popped i lo hi
  · intro i hi
    rw [same _ (by dsimp; omega) (by dsimp; omega)]
    exact h.value i hi
  · intro i hi
    rw [same _ (by dsimp; omega) (by dsimp; omega)]
    exact h.progress i hi

private theorem Source.mark {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit} {copied : Nat}
    (h : Source input width source pending tokens digits copied)
    (copiedInside : copied < digits.length)
    (cursor : input.pos = (anchor width source+(copied : Int),2)) :
    ∃ actions, Runs (InkReduction.stampAt progressPort 1) input
        (write input progressPort (digitGlyph 1),true) actions ∧
      Source (write input progressPort (digitGlyph 1)) width source pending tokens digits (copied+1) := by
  have sampleBlank : sample input progressPort = none := by
    have visible := h.progress copied (by omega)
    simpa [sample, cursor, shift] using visible
  obtain ⟨actions, ran⟩ := stampAt_runs input progressPort 1 sampleBlank
  have unchanged (site : Site) (safe : site.2 ≠ 3) :
      (write input progressPort (digitGlyph 1)).ink site = input.ink site := by
    simp only [write, cursor, shift, Int.add_zero]
    exact ite_eq_right (fun eq => safe (congrArg Prod.snd eq))
  refine ⟨actions, ran, ⟨h.rail.congr (fun x => unchanged (x,0) (by dsimp; omega)), ?_, ?_, ?_, ?_⟩⟩
  · intro i lo hi
    rw [unchanged _ (by dsimp; omega)]
    exact h.done i lo hi
  · intro i lo hi
    rw [unchanged _ (by dsimp; omega)]
    exact h.popped i lo hi
  · intro i hi
    rw [unchanged _ (by dsimp; omega)]
    exact h.value i hi
  · intro i hi
    by_cases atNew : i = copied
    · subst i
      simp [write, cursor, shift]
    · have before : i < copied+1 ↔ i < copied := by omega
      have unequal : (i : Int) ≠ (copied : Int) := by omega
      simp [write, cursor, shift, unequal, before, h.progress i hi]

theorem ferryDigits_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (sourceBefore : source < pending) (pendingBound : pending ≤ tokens.length)
    (widthBound : (digits.length : Int) < pitch width)
    (deposit : Digit → Code limits) (placed : Nat → (Site → Option (Glyph limits)) → Prop)
    (placed_mark : ∀ (board : Board limits) (i : Nat), i < digits.length →
      board.pos = (anchor width source+(i : Int),2) → placed i board.ink →
      placed i (write board progressPort (digitGlyph 1)).ink)
    (depositRuns : ∀ i (inside : i < digits.length) (board : Board limits),
      board.pos = (anchor width pending,0) → placed i board.ink →
      ∃ output actions, Runs (deposit digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ placed (i+1) output.ink ∧
        ∀ site : Site, -2 ≤ site.2 → site.2 ≤ 3 → output.ink site = board.ink site)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width source,2)) (empty : placed 0 input.ink) :
    ∃ output actions, Runs (InkReduction.forDigits valuePort (ferryDigit deposit)) input (output,true) actions ∧
      output.pos = (anchor width source+(digits.length : Int),2) ∧
      Source output width source pending tokens digits digits.length ∧ placed digits.length output.ink := by
  let state (n : Nat) (board : Board limits) :=
    board.pos = (anchor width source+(n : Int),2) ∧
    Source board width source pending tokens digits n ∧ placed n board.ink
  have visible (n : Nat) (inside : n ≤ digits.length) (board : Board limits)
      (s : state n board) : sample board valuePort = digits[n]?.map digitGlyph := by
    simpa [sample, s.1, shift] using s.2.1.value n inside
  have one (n : Nat) (inside : n < digits.length) (board : Board limits)
      (s : state n board) :
      ∃ output actions, Runs (ferryDigit deposit digits[n]) board (output,true) actions ∧
        state (n+1) output := by
    obtain ⟨head, marked, updated⟩ := s.2.1.mark inside s.1
    let written := write board progressPort (digitGlyph 1)
    have here : written.pos = (anchor width source+(n : Int),2) := s.1
    obtain ⟨atSource, westActions, moved, atStart, westInk⟩ :=
      toAnchor_runs updated.rail (by omega) (by omega) here
    have src : Source atSource width source pending tokens digits (n+1) :=
      updated.congr (fun site _ _ => congrFun westInk site)
    obtain ⟨atOperator, eastActions, searched, atPending, eastInk⟩ :=
      seekPending_runs src.rail (by omega) pendingBound atStart src.done
    obtain ⟨deposited, depositedActions, put, still, _loaded, preserved⟩ :=
      depositRuns n inside atOperator atPending
        (by rw [eastInk, westInk]; exact placed_mark board n inside s.1 s.2.2)
    have now : Source deposited width source pending tokens digits (n+1) :=
      (src.congr (fun site _ _ => congrFun eastInk site)).congr preserved
    obtain ⟨again, backActions, back, arrived, backInk⟩ :=
      seekLive_runs now.rail sourceBefore pendingBound (still.trans atPending) now.popped
    have next : Source again width source pending tokens digits (n+1) :=
      now.congr (fun site _ _ => congrFun backInk site)
    obtain ⟨output, readActions, readNext, his, readInk⟩ :=
      toUnread_runs arrived (fun k hk => next.progress k (by omega))
    have progressed : state (n+1) output :=
      ⟨his, next.congr (fun site _ _ => congrFun readInk site), by simpa [readInk, backInk] using _loaded⟩
    obtain ⟨actions, ran⟩ := runs_then ⟨head,marked⟩
      (runs_then ⟨westActions,moved⟩ (runs_then ⟨eastActions,searched⟩
        (runs_then ⟨depositedActions,put⟩ (runs_then ⟨backActions,back⟩ ⟨readActions,readNext⟩))))
    exact ⟨output,actions,ran,progressed⟩
  exact forDigits_indexed_runs valuePort (ferryDigit deposit) digits state visible one input
    ⟨by simpa using cursor,ready,empty⟩

/-- Gather a live row, mark its token popped, and return to the pending operator. -/
theorem gather_runs {input : Board limits} {width source pending : Nat}
    {tokens : List Token} {digits : List Digit}
    (sourceBefore : source < pending) (pendingBound : pending ≤ tokens.length)
    (widthBound : (digits.length : Int) < pitch width)
    (deposit : Digit → Code limits) (placed : Nat → (Site → Option (Glyph limits)) → Prop)
    (placed_mark : ∀ (board : Board limits) (i : Nat), i < digits.length →
      board.pos = (anchor width source+(i : Int),2) → placed i board.ink →
      placed i (write board progressPort (digitGlyph 1)).ink)
    (placed_retire : ∀ board : Board limits,
      board.pos = (anchor width source,0) → placed digits.length board.ink →
      placed digits.length (write board poppedPort (digitGlyph 1)).ink)
    (depositRuns : ∀ i (inside : i < digits.length) (board : Board limits),
      board.pos = (anchor width pending,0) → placed i board.ink →
      ∃ output actions, Runs (deposit digits[i]) board (output,true) actions ∧
        output.pos = board.pos ∧ placed (i+1) output.ink ∧
        ∀ site : Site, -2 ≤ site.2 → site.2 ≤ 3 → output.ink site = board.ink site)
    (ready : Source input width source pending tokens digits 0)
    (cursor : input.pos = (anchor width pending,0)) (empty : placed 0 input.ink) :
    ∃ output actions, Runs (gather deposit) input (output,true) actions ∧
      output.pos = (anchor width pending,0) ∧ placed digits.length output.ink ∧
      Rail output width tokens ∧
      (∀ i, source ≤ i → i < pending → (output.ink (anchor width i,-2)).isSome) := by
  obtain ⟨live, head, found, atLive, liveInk⟩ :=
    seekLive_runs ready.rail sourceBefore pendingBound cursor ready.popped
  have liveSource : Source live width source pending tokens digits 0 :=
    ready.congr (fun site _ _ => congrFun liveInk site)
  obtain ⟨first, up, atFirst, firstPos, firstInk⟩ :=
    toUnread_runs (j := 0) atLive (fun k hk => liveSource.progress k (by omega))
  have firstSource : Source first width source pending tokens digits 0 :=
    liveSource.congr (fun site _ _ => congrFun firstInk site)
  obtain ⟨after, next, ferried, afterPos, copied, full⟩ :=
    ferryDigits_runs sourceBefore pendingBound widthBound deposit placed placed_mark depositRuns
      firstSource (by simpa using firstPos) (by rwa [firstInk, liveInk])
  obtain ⟨back, down, walked, backPos, backInk⟩ :=
    toAnchor_runs copied.rail (by omega) widthBound afterPos
  have backSource : Source back width source pending tokens digits digits.length :=
    copied.congr (fun site _ _ => congrFun backInk site)
  have blank : sample back poppedPort = none := by
    simpa [sample, shift, backPos] using backSource.popped source (by omega) sourceBefore
  obtain ⟨marked, marking⟩ := stampAt_runs back poppedPort 1 blank
  let retired := write back poppedPort (digitGlyph 1)
  have otherRows (x y : Int) (different : y ≠ -2) : retired.ink (x,y) = back.ink (x,y) := by
    simp [retired, write, shift, backPos, different]
  have retiredRail : Rail retired width tokens :=
    backSource.rail.congr (fun x => otherRows x 0 (by decide))
  have retiredDone (i : Nat) (lo : source ≤ i) (hi : i ≤ pending) :
      (retired.ink (anchor width i,-1)).isSome = decide (i < pending) := by
    rw [otherRows _ _ (by decide)]
    exact backSource.done i lo hi
  have retiredPos : retired.pos = (anchor width source,0) := backPos
  obtain ⟨output, tail, returned, atEnd, same⟩ :=
    seekPending_runs retiredRail (by omega) pendingBound retiredPos retiredDone
  obtain ⟨actions, ran⟩ := runs_then ⟨head,found⟩
    (runs_then ⟨up,atFirst⟩ (runs_then ⟨next,ferried⟩
      (runs_then ⟨down,walked⟩ (runs_then ⟨marked,marking⟩ ⟨tail,returned⟩))))
  refine ⟨output, actions, ran, atEnd, ?_, retiredRail.congr (fun x => congrFun same (x,0)), ?_⟩
  · rw [same]
    exact placed_retire back backPos (by rwa [backInk])
  · intro i lo hi
    rw [same]
    by_cases eq : i = source
    · subst i
      simp [retired, write, backPos, shift]
    · have before : source < i := by omega
      have popped := backSource.popped i lo hi
      have distinct : anchor width i ≠ anchor width source := by
        have lt : (source : Int) < (i : Int) := by omega
        have ordered := Int.mul_lt_mul_of_pos_left lt (pitch_pos width)
        unfold anchor
        omega
      simp [retired, write, backPos, shift, distinct, before, popped]

end Grade4.InkExpr
