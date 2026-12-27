import InkDivideTracks

/-! Decimal long division on fresh work bands. The right side of each band holds the
remainder and divisor, least significant digit first. On the left, the unread dividend
begins at its most significant remaining digit and the quotient begins at its units digit. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Grade4.InkDivide
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

abbrev flag := offset (-1) 0
abbrev unread := offset (-2) 0

private def stamp (target : Offset limits) (digit : Digit) : Code limits :=
  .inferAt ⟨target, [], by simp, by simp, by decide, [(digitGlyph digit, [])],
    by decide +revert, by simp⟩ .stop

private def scanRight : Code limits := .sweep hasColumn (.move east .stop) .stop

private def copyDivisor : Code limits :=
  .move south (append (transfer (offset 0 3) (offset 0 (-4)) (by decide)) (.move north .stop))

private def copyPair (source : Offset limits) (different : offset 0 (-3) ≠ source) :
    Code limits :=
  .move west (append (transfer source (offset 0 (-3)) different) copyDivisor)

/-- At four rows below the old head, walk left and transfer both right-hand tracks.
On bring-down, the old remainder shifts right by one column. -/
def copyRight (source : Offset limits) (different : offset 0 (-3) ≠ source)
    (guide : Offset limits := offset (-1) 2) : Code limits :=
  .sweep (.occupied guide) (copyPair source different) .stop

private def bringRight : Code limits :=
  append (copyRight (offset (-1) 4) (by decide) (offset (-2) 2))
    (copyPair (offset (-2) 4) (by decide))

/-- Return from the end of a left-margin track to the band head. -/
def rewindLeft (check : Offset limits) : Code limits :=
  .sweep (.occupied check) (.move east .stop) (.move east (.move east .stop))

/-- Copies the unread track from the left margin. Advancing its source consumes its leading digit. -/
private def copyUnread (source : Offset limits) (different : offset 0 (-4) ≠ source) :
    Code limits :=
  .move west (.move west
    (append (transferRow source (offset 0 (-4)) different west)
      (rewindLeft (offset 1 (-4)))))

private def quotientTail (target : Offset limits) (different : target ≠ offset 0 4) :
    Code limits :=
  append (transferRow (offset 0 4) target different west)
    (rewindLeft (offset 1 4))

private def bringQuotient : Code limits :=
  .move west (.move west (append
    (stamp (offset 0 (-3)) 0) (quotientTail (offset (-1) (-3)) (by decide))))

private def increment (digit : Digit) : Digit := units (digit.val + 1)

private def copyQuotient (transform : Digit → Digit) : Code limits :=
  .move west (.move west
    (.inferAt (transferTable (offset 0 4) (offset 0 (-3)) (by decide) transform)
      (.move west (quotientTail (offset 0 (-3)) (by decide)))))

/-- Finish the move to the fresh band and enable a trial there if needed. -/
private def finishBand (tryAgain : Bool) : Code limits :=
  append (walkBy south 4) (if tryAgain then stamp flag 1 else .stop)

/-- Complete the left-hand work after the right-hand tracks were copied. -/
private def finishTracks (unreadSource : Offset limits) (different : offset 0 (-4) ≠ unreadSource)
    (quotient : Code limits) (tryAgain : Bool) : Code limits :=
  .move north (append (copyUnread unreadSource different) (append quotient (finishBand tryAgain)))

/-- Bring down one dividend digit and open a new quotient digit. -/
def bringDown : Code limits :=
  append scanRight (append (walkBy south 4)
    (append bringRight (finishTracks (offset (-1) 3) (by decide) bringQuotient true)))

/-- Transfer a completed subtraction to a new band according to its terminal carry. -/
def routeTrial (success : Bool) : Code limits :=
  append (walkBy south 4)
    (append (if success then copyRight (offset 0 3) (by decide)
      else copyRight (offset 0 4) (by decide))
      (finishTracks (offset 0 3) (by decide) (copyQuotient (if success then increment else id)) success))

/-- Move to the next band, using the subtraction's terminal carry. -/
def afterSubtraction : Code limits :=
  .sweep (.isGlyph (offset 0 2) (carryGlyph 0)) (routeTrial false)
    (.sweep (.isGlyph (offset 0 2) (carryGlyph 1)) (routeTrial true) .stop)

/-- A single subtraction attempt, starting with the shared subtraction program. -/
def trial : Code limits := append InkSubtract.program afterSubtraction

/-- Produce one quotient digit by subtracting until the first failed attempt. -/
def quotientDigit : Code limits :=
  append bringDown (.sweep (.occupied flag) trial .stop)

/-- Produce every quotient digit, consuming the dividend from left to right. -/
def accumulate : Code limits := .sweep (.occupied unread) quotientDigit .stop

/-- Finish at the right edge of the remainder so the result width is visible. -/
def program : Code limits := append accumulate scanRight

/-- The dividend is written once, most significant digit first. -/
def dividendDigits (input : DivmodInput) : List Digit :=
  ((decimalColumns input.1 0).map Prod.fst).reverse

/-- Align the divisor against the zero remainder, reserving an extra high place. -/
def initialColumns (input : DivmodInput) : Columns :=
  let divisor := (decimalColumns 0 input.2.val).map Prod.snd
  let width := max (dividendDigits input).length divisor.length + 1
  (divisor ++ List.replicate (width - divisor.length) 0).map (fun d => (0,d))

/-- Print each operand once and leave the work area empty. -/
def display (input : DivmodInput) : Board limits :=
  let digits := dividendDigits input
  let columns := initialColumns input
  ⟨fun (x,y) =>
    if x ≤ -2 ∧ y = 0 then digits[(-x-2).toNat]?.map digitGlyph
    else if 0 ≤ x then
      if y = 0 then columns[x.toNat]?.map (digitGlyph ∘ Prod.fst)
      else if y = -2 then columns[x.toNat]?.map (digitGlyph ∘ Prod.snd)
      else none
    else none, (0,0)⟩

/-- Read a contiguous little-endian row in the indicated horizontal direction. -/
private def readRow (exactWidth : Bool) (board : Board limits) (x y direction : Int) (fuel : Nat) : Option Nat :=
  match fuel with
  | 0 => if InkDecimal.read board x y = none then some 0 else none
  | fuel + 1 =>
    match InkDecimal.read board x y with
    | none => if exactWidth then none else some 0
    | some digit =>
      if digit.val < 10 then
        (readRow exactWidth board (x + direction) y direction fuel).map (digit.val + 10 * ·)
      else none

/-- Decode only the written quotient and remainder tracks in the final band. -/
def readout (board : Board limits) : Option (Nat × Nat) := do
  let width := board.pos.1.toNat
  let y := board.pos.2
  guard (0 < width ∧ y < 0)
  guard ((InkDecimal.read board (-2) (y+1)).isSome)
  guard ((InkDecimal.read board 0 y).isSome)
  let quotient ← readRow false board (-2) (y+1) (-1) width
  let remainder ← readRow true board 0 y 1 width
  pure (quotient, remainder)

/-- The same long division is used when converting an improper fraction. -/
def asDivisionInput (input : ImproperInput) : DivmodInput :=
  (input.val.num, ⟨input.val.den, by have h := input.property.1; omega⟩)

def displayImproper (input : ImproperInput) : Board limits := display (asDivisionInput input)

/-- Read the retained divisor as the denominator of the mixed number. -/
def readoutMixed (board : Board limits) : Option MixedForm := do
  let (whole, rem) ← readout board
  let den ← readRow true board 0 (board.pos.2-2) 1 board.pos.1.toNat
  if valid : 0 < whole ∧ 2 ≤ den ∧ rem < den then
    some ⟨whole, rem, den, valid.1, valid.2.1, valid.2.2⟩
  else none

private theorem copy_pair_runs (source : Offset limits) (different : offset 0 (-3) ≠ source)
    (board : Board limits) (x y : Int) (rem divisor : Digit)
    (cursor : board.pos = (x+1,y))
    (storedRem : InkDecimal.read board (x+source.val.1) (y+source.val.2) = some (digitGlyph rem))
    (storedDivisor : InkDecimal.read board x (y+2) = some (digitGlyph divisor))
    (freshRem : InkDecimal.read board x (y-3) = none)
    (freshDivisor : InkDecimal.read board x (y-5) = none) :
    ∃ next actions, Runs (copyPair source different) board (next,true) actions ∧
      next.pos = (x,y) ∧
      ∀ u v, InkDecimal.read next u v =
        if (u,v) = (x,y-3) then some (digitGlyph rem)
        else if (u,v) = (x,y-5) then some (digitGlyph divisor)
        else InkDecimal.read board u v := by
  let westward := moveBy west board
  let withRem := write westward (offset 0 (-3)) (digitGlyph rem)
  let southward := moveBy south withRem
  let withDivisor := write southward (offset 0 (-4)) (digitGlyph divisor)
  let next := moveBy north withDivisor
  have westPos : westward.pos = (x,y) := by
    simp [westward, moveBy, shift, cursor] <;> omega
  have southPos : southward.pos = (x,y-1) := by
    simp [southward, withRem, moveBy, write, shift, westPos, Int.sub_eq_add_neg]
  have remRead : sample westward source = some (digitGlyph rem) := by
    change board.ink (shift westward.pos source.val) = _
    rw [westPos]
    exact storedRem
  have remBlank : sample westward (offset 0 (-3)) = none := by
    change board.ink (shift westward.pos (0,-3)) = _
    rw [westPos]
    simpa [shift, InkDecimal.read, Int.sub_eq_add_neg] using freshRem
  have remWrite (u v : Int) : InkDecimal.read withRem u v =
      if (u,v) = (x,y-3) then some (digitGlyph rem) else InkDecimal.read board u v := by
    change (if (u,v) = shift westward.pos (0,-3) then
      some (digitGlyph rem) else InkDecimal.read board u v) = _
    rw [westPos]
    simp [shift, Int.sub_eq_add_neg]
  have divRead : sample southward (offset 0 3) = some (digitGlyph divisor) := by
    change InkDecimal.read withRem (southward.pos.1 + 0) (southward.pos.2 + 3) = _
    rw [southPos]
    simpa [remWrite, show y-1+3 = y+2 by omega, show y+2 ≠ y-3 by omega] using storedDivisor
  have divBlank : sample southward (offset 0 (-4)) = none := by
    change InkDecimal.read withRem (southward.pos.1 + 0) (southward.pos.2 + (-4)) = _
    rw [southPos]
    simpa [remWrite, show y-1 + -4 = y-5 by omega, show y-5 ≠ y-3 by omega] using freshDivisor
  have westRan : ∃ actions, Runs (.move west .stop) board (westward,true) actions :=
    ⟨[.move west], ⟨2, [Ink.walk], rfl⟩⟩
  have southRan : ∃ actions, Runs (.move south .stop) withRem (southward,true) actions :=
    ⟨[.move south], ⟨2, [Ink.walk], rfl⟩⟩
  have northRan : ∃ actions, Runs (.move north .stop) withDivisor (next,true) actions :=
    ⟨[.move north], ⟨2, [Ink.walk], rfl⟩⟩
  have divisorRan : ∃ actions, Runs copyDivisor withRem (next,true) actions :=
    runs_then southRan (runs_then (transfer_runs _ _ (by decide) id _ divisor divRead divBlank) northRan)
  obtain ⟨actions, executed⟩ := runs_then westRan
    (runs_then (transfer_runs _ _ different id _ rem remRead remBlank) divisorRan)
  refine ⟨next, actions, executed, ?_, ?_⟩
  · simp [next, withDivisor, write, moveBy, shift, southPos]
  · intro u v
    have finalWrite : InkDecimal.read next u v =
        if (u,v) = (x,y-5) then some (digitGlyph divisor) else InkDecimal.read withRem u v := by
      change (if (u,v) = shift southward.pos (0,-4) then
        some (digitGlyph divisor) else InkDecimal.read withRem u v) = _
      rw [southPos]
      simp [shift, show y-1 + (-4) = y-5 by omega]
    rw [finalWrite, remWrite]
    split <;> split <;> try rfl
    rename_i bottom top
    have bottomY := congrArg Prod.snd bottom
    have topY := congrArg Prod.snd top
    simp at bottomY topY
    omega

private theorem copyPair_confines (region : Site → Prop) (source : Offset limits)
    (different : offset 0 (-3) ≠ source) (input output : Board limits) (x y : Int)
    (cursor : input.pos = (x+1,y)) (actions : List (Action limits))
    (ran : Runs (copyPair source different) input (output,true) actions)
    (reads : region (x+source.val.1,y+source.val.2) ∧ region (x,y+2))
    (writes : region (x,y-3) ∧ region (x,y-5)) :
    confines region input.pos actions := by
  have sites : straightPorts input.pos (copyPair source different) =
      some [(x,y-3),(x+source.val.1,y+source.val.2),(x,y-5),(x,y+2)] := by
    rw [cursor]
    change some [(x+1+(-1)+0,y+0+(-3)),
      (x+1+(-1)+source.val.1,y+0+source.val.2),
      (x+1+(-1)+0+0,y+0+(-1)+(-4)),
      (x+1+(-1)+0+0,y+0+(-1)+3)] = _
    simp [show x+1+(-1)=x by omega,show y+(-1)+(-4)=y-5 by omega,
      show y+(-1)+3=y+2 by omega,Int.sub_eq_add_neg]
  apply straightConfines sites _ ran
  intro p listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with same | same | same | same <;> subst p
  · exact writes.1
  · exact reads.1
  · exact writes.2
  · exact reads.2

/-- Rewind across the two right-hand tracks, copying them to fresh rows. -/
theorem copyRight_confined_runs (source : Offset limits) (different : offset 0 (-3) ≠ source)
    (guide : Offset limits)
    (safeRem : source.val.2 ≠ -3) (safeDivisor : source.val.2 ≠ -5)
    (guideOffRem : guide.val.2 ≠ -3) (guideOffDivisor : guide.val.2 ≠ -5)
    (input : Board limits) (x y : Int) (columns : Columns)
    (cursor : input.pos = (x+columns.length,y))
    (guideCells : ∀ i : Nat, i ≤ columns.length →
      (InkDecimal.read input (x+(i : Int)+guide.val.1) (y+guide.val.2)).isSome = decide (0 < i))
    (readRem : ∀ i : Nat, i < columns.length →
      InkDecimal.read input (x+(i : Int)+source.val.1) (y+source.val.2) =
        columns[i]?.map (digitGlyph ∘ Prod.fst))
    (readDivisor : ∀ i : Nat, i < columns.length →
      InkDecimal.read input (x+i) (y+2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (freshRem : ∀ i : Nat, i < columns.length → InkDecimal.read input (x+i) (y-3) = none)
    (freshDivisor : ∀ i : Nat, i < columns.length → InkDecimal.read input (x+i) (y-5) = none)
    (region : Site → Prop)
    (guardSafe : ∀ i : Nat, i ≤ columns.length → region (x+(i : Int)+guide.val.1,y+guide.val.2))
    (pairSafe : ∀ i : Nat, i < columns.length →
      (region (x+(i : Int)+source.val.1,y+source.val.2) ∧ region (x+i,y+2)) ∧
      (region (x+i,y-3) ∧ region (x+i,y-5))) :
    ∃ output actions, Runs (copyRight source different guide) input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = (x,y) ∧
      (∀ i : Nat, i < columns.length →
        InkDecimal.read output (x+i) (y-3) = columns[i]?.map (digitGlyph ∘ Prod.fst) ∧
        InkDecimal.read output (x+i) (y-5) = columns[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      ∀ u v, (v ≠ y-3 ∧ v ≠ y-5) ∨ u < x ∨ x + (columns.length : Int) ≤ u →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  let width := columns.length
  let invariant (n : Nat) (board : Board limits) :=
    board.pos = (x+((width-n : Nat) : Int),y) ∧
    (∀ i : Nat, width-n ≤ i → i < width →
      InkDecimal.read board (x+i) (y-3) = columns[i]?.map (digitGlyph ∘ Prod.fst) ∧
      InkDecimal.read board (x+i) (y-5) = columns[i]?.map (digitGlyph ∘ Prod.snd)) ∧
    (∀ u v, (v ≠ y-3 ∧ v ≠ y-5) ∨ u < x+((width-n : Nat) : Int) ∨ x + (width : Int) ≤ u →
      InkDecimal.read board u v = InkDecimal.read input u v)
  have step (n : Nat) (before : n < width) (board : Board limits) (ready : invariant n board) :
      sees board (.occupied guide) = true ∧
      ∃ next actions, Runs (copyPair source different) board (next,true) actions ∧
        confines region board.pos actions ∧ invariant (n+1) next := by
    let i := width-(n+1)
    have inside : i < width := by dsimp [i]; omega
    have point : board.pos = (x+(i : Int)+1,y) := by
      rw [ready.1]
      congr 1
      dsimp [i]
      omega
    have leftDigit : InkDecimal.read board (x+(i : Int)+source.val.1) (y+source.val.2) =
        some (digitGlyph columns[i].1) := by
      rw [ready.2.2 _ _ (.inl (by omega)), readRem i inside]
      simp [List.getElem?_eq_getElem inside]
    have rightDigit : InkDecimal.read board (x+i) (y+2) = some (digitGlyph columns[i].2) := by
      rw [ready.2.2 _ _ (.inl (by omega)), readDivisor i inside]
      simp [List.getElem?_eq_getElem inside]
    have signal : sees board (.occupied guide) = true := by
      change (InkDecimal.read board _ _).isSome = true
      simp only [point]
      rw [ready.2.2 _ _ (.inl (by omega))]
      have cast : x + (i : Int) + 1 + guide.val.1 = x + ((i+1 : Nat) : Int) + guide.val.1 := by omega
      rw [cast, guideCells (i+1) (by omega)]
      simp
    obtain ⟨next, actions, ran, position, effect⟩ :=
      copy_pair_runs source different board (x+i) y columns[i].1 columns[i].2 point
        leftDigit rightDigit
        ((ready.2.2 _ _ (.inr (.inl (by dsimp [i]; omega)))).trans (freshRem i inside))
        ((ready.2.2 _ _ (.inr (.inl (by dsimp [i]; omega)))).trans (freshDivisor i inside))
    refine ⟨signal, next, actions, ran, copyPair_confines region source different board next (x+i) y point actions ran
      (pairSafe i inside).1 (pairSafe i inside).2, position, ?_, ?_⟩
    · intro j since within
      change i ≤ j at since
      by_cases same : j = i
      · subst j
        simp [effect, List.getElem?_eq_getElem inside, show y-5 ≠ y-3 by omega]
      · have notAt : x+(j : Int) ≠ x+i := by omega
        obtain ⟨rem, div⟩ := ready.2.1 j (by dsimp [i] at since same; omega) within
        simp [effect, notAt, rem, div]
    · intro u v outside
      have unusedRem : (u,v) ≠ (x+(i : Int),y-3) := by
        intro hit
        have ⟨hx,hy⟩ := Prod.mk.inj hit
        change (v ≠ y-3 ∧ v ≠ y-5) ∨ u < x + (i : Int) ∨ x+(width : Int) ≤ u at outside
        omega
      have unusedDiv : (u,v) ≠ (x+(i : Int),y-5) := by
        intro hit
        have ⟨hx,hy⟩ := Prod.mk.inj hit
        change (v ≠ y-3 ∧ v ≠ y-5) ∨ u < x + (i : Int) ∨ x+(width : Int) ≤ u at outside
        omega
      rw [effect, ite_eq_right unusedRem, ite_eq_right unusedDiv]
      apply ready.2.2
      change (v ≠ y-3 ∧ v ≠ y-5) ∨ u < x + (i : Int) ∨ x+(width : Int) ≤ u at outside
      dsimp [i] at outside
      omega
  have halt (board : Board limits) (ready : invariant width board) :
      sees board (.occupied guide) = false := by
    have position : board.pos = (x,y) := by simpa using ready.1
    change (InkDecimal.read board _ _).isSome = false
    rw [position]
    rw [ready.2.2 _ _ (.inl (by omega))]
    simpa using guideCells 0 (Nat.zero_le _)
  have initial : invariant 0 input := ⟨by simpa [width] using cursor, by omega, fun _ _ _ => rfl⟩
  obtain ⟨output, actions, ran, confined, pos, written, frame⟩ :=
    confinedSweep region (.occupied guide) (copyPair source different) invariant width
      (fun i hi board ready => by
        simpa [sensorPort,ready.1,shift] using guardSafe (width-i) (by dsimp [width]; omega))
      step halt input initial
  refine ⟨output, actions, ran, confined, by simpa using pos, ?_, ?_⟩
  · simpa [width] using written
  · simpa [width] using frame

theorem copyRight_runs (source : Offset limits) (different : offset 0 (-3) ≠ source)
    (guide : Offset limits)
    (safeRem : source.val.2 ≠ -3) (safeDivisor : source.val.2 ≠ -5)
    (guideOffRem : guide.val.2 ≠ -3) (guideOffDivisor : guide.val.2 ≠ -5)
    (input : Board limits) (x y : Int) (columns : Columns)
    (cursor : input.pos = (x+columns.length,y))
    (guideCells : ∀ i : Nat, i ≤ columns.length →
      (InkDecimal.read input (x+(i : Int)+guide.val.1) (y+guide.val.2)).isSome = decide (0 < i))
    (readRem : ∀ i : Nat, i < columns.length →
      InkDecimal.read input (x+(i : Int)+source.val.1) (y+source.val.2) =
        columns[i]?.map (digitGlyph ∘ Prod.fst))
    (readDivisor : ∀ i : Nat, i < columns.length →
      InkDecimal.read input (x+i) (y+2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (freshRem : ∀ i : Nat, i < columns.length → InkDecimal.read input (x+i) (y-3) = none)
    (freshDivisor : ∀ i : Nat, i < columns.length → InkDecimal.read input (x+i) (y-5) = none) :
    ∃ output actions, Runs (copyRight source different guide) input (output,true) actions ∧
      output.pos = (x,y) ∧
      (∀ i : Nat, i < columns.length →
        InkDecimal.read output (x+i) (y-3) = columns[i]?.map (digitGlyph ∘ Prod.fst) ∧
        InkDecimal.read output (x+i) (y-5) = columns[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      ∀ u v, (v ≠ y-3 ∧ v ≠ y-5) ∨ u < x ∨ x + (columns.length : Int) ≤ u →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨output,actions,ran,_,pos,written,frame⟩ :=
    copyRight_confined_runs source different guide safeRem safeDivisor guideOffRem guideOffDivisor
      input x y columns cursor guideCells readRem readDivisor freshRem freshDivisor
      (fun _ => True) (fun _ _ => trivial) (fun _ _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩)
  exact ⟨output,actions,ran,pos,written,frame⟩

/-- A left-margin track, starting two columns west of the head. -/
def LeftTrack (board : Board limits) (y : Int) (digits : List Digit) : Prop :=
  ∀ i : Nat, InkDecimal.read board (-2-(i : Int)) y = digits[i]?.map digitGlyph

theorem rewindLeft_confined_runs (check : Offset limits) (horizontal : check.val.1 = 1)
    (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (-2-(digits.length : Int),y))
    (loaded : LeftTrack input (y+check.val.2) digits)
    (boundary : InkDecimal.read input (-1) (y+check.val.2) = none)
    (region : Site → Prop)
    (safe : ∀ u, -1-(digits.length : Int) ≤ u → u ≤ -1 → region (u,y+check.val.2)) :
    ∃ output actions, Runs (rewindLeft check) input (output,true) actions ∧
      confines region input.pos actions ∧ output.ink = input.ink ∧ output.pos = (0,y) := by
  have senses (i : Nat) (within : i ≤ digits.length) :
      sees { input with pos := along input.pos east i } (.occupied check) =
        decide (i < digits.length) := by
    change (input.ink (shift (along input.pos east i) check.val)).isSome = _
    have atSite : shift (along input.pos east i) check.val =
        (-2-(digits.length : Int)+(i : Int)+1,y+check.val.2) := by
      simp [along, shift, cursor, horizontal]
    rw [atSite]
    by_cases inside : i < digits.length
    · let j := digits.length - (i + 1)
      have location : -2-(digits.length : Int)+(i : Int)+1 = -2-(j : Int) := by
        dsimp [j]
        omega
      rw [location, show input.ink (-2-(j : Int), y+check.val.2) = _ from loaded j]
      simp [List.getElem?_eq_getElem (show j < digits.length by dsimp [j]; omega), inside]
    · have location : -2-(digits.length : Int)+(i : Int)+1 = -1 := by omega
      rw [location, show input.ink (-1,y+check.val.2) = none from boundary]
      simp [inside]
  obtain ⟨atStart, actions, ran, scannedSafe, ink, point⟩ :=
    scan_confined_runs (.occupied check) east input digits.length senses region (fun i hi => by
      simp only [sensorPort]
      rw [show shift (along input.pos east i) check.val =
          (-2-(digits.length : Int)+(i : Int)+1,y+check.val.2) by
        simp [along,shift,cursor,horizontal]]
      exact safe _ (by omega) (by omega))
  obtain ⟨output, later, final, walkedSafe, finalInk, finalPos⟩ :=
    walkBy_confined_runs region east 2 atStart
  obtain ⟨ran, confined⟩ := confinedThen ran final scannedSafe walkedSafe
  refine ⟨output, actions++later, ran, confined, finalInk.trans ink, ?_⟩
  rw [finalPos,point,cursor]
  simp [along,shift]

theorem rewindLeft_runs (check : Offset limits) (horizontal : check.val.1 = 1)
    (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (-2-(digits.length : Int),y))
    (loaded : LeftTrack input (y+check.val.2) digits)
    (boundary : InkDecimal.read input (-1) (y+check.val.2) = none) :
    ∃ output actions, Runs (rewindLeft check) input (output,true) actions ∧
      output.ink = input.ink ∧ output.pos = (0,y) := by
  obtain ⟨output,actions,ran,_,ink,pos⟩ :=
    rewindLeft_confined_runs check horizontal input y digits cursor loaded boundary
      (fun _ => True) (fun _ _ _ => trivial)
  exact ⟨output,actions,ran,ink,pos⟩

/-- Transport the unread dividend to the next band, either unchanged or after removing
the digit just brought down. -/
theorem copyUnread_confined_runs (source : Offset limits) (different : offset 0 (-4) ≠ source)
    (sourceRow : source.val.2 ≠ -4) (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (0,y))
    (loaded : ∀ i : Nat, InkDecimal.read input (-2-(i : Int)+source.val.1) (y+source.val.2) =
      digits[i]?.map digitGlyph)
    (target : LeftTrack input (y-4) [])
    (boundary : InkDecimal.read input (-1) (y-4) = none)
    (region : Site → Prop)
    (sourceSafe : ∀ i ≤ digits.length,
      region (-2-(i : Int)+source.val.1,y+source.val.2))
    (targetSafe : ∀ u, -2-(digits.length : Int) ≤ u → u ≤ -1 → region (u,y-4)) :
    ∃ output actions, Runs (copyUnread source different) input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = (0,y) ∧ LeftTrack output (y-4) digits ∧
      ∀ u v, v ≠ y-4 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨first, steps, start, startSafe, leftInk, leftPos⟩ := walkBy_confined_runs region west 2 input
  have atFirst : first.pos = (-2,y) := by simp [leftPos, cursor, shift]
  have sourceDigits (i : Nat) : first.ink (shift (along first.pos west i) source.val) =
      digits[i]?.map digitGlyph := by
    rw [leftInk, atFirst]
    simpa [along, shift, InkDecimal.read, Int.sub_eq_add_neg] using loaded i
  have toAddr (i : Nat) : shift (along first.pos west i) (offset 0 (-4)).val =
      (-2-(i : Int),y-4) := by
    simp [along, shift, atFirst, Int.sub_eq_add_neg]
  have targetBlank (i : Nat) (_ : i < digits.length) :
      first.ink (shift (along first.pos west i) (offset 0 (-4)).val) = none := by
    rw [toAddr, leftInk]
    exact target i
  obtain ⟨last, work, copied, copiedSafe, atLast, row, frame⟩ :=
    transferRow_confined_runs source (offset 0 (-4)) different west rfl sourceRow id
      first digits sourceDigits targetBlank region
      (fun i hi => by simpa [along,shift,atFirst,Int.sub_eq_add_neg] using sourceSafe i hi)
      (fun i hi => by rw [toAddr]; exact targetSafe _ (by omega) (by omega))
  have unchanged (u v : Int) (outside : v ≠ y-4 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int)) :
      InkDecimal.read last u v = InkDecimal.read input u v := by
    change last.ink (u,v) = input.ink (u,v)
    rw [frame, leftInk]
    intro i inside equal
    rw [toAddr] at equal
    have ⟨hx,hy⟩ := Prod.mk.inj equal
    omega
  have written : LeftTrack last (y-4) digits := by
    intro i
    by_cases inside : i < digits.length
    · have entry := row i inside
      rw [toAddr] at entry
      simpa [InkDecimal.read, Function.comp_def] using entry
    · rw [unchanged _ _ (Or.inr (Or.inr (by omega)))]
      have noDigit : digits[i]? = none := List.getElem?_eq_none (by omega)
      rw [target i, noDigit]
      rfl
  have atEnd : last.pos = (-2-(digits.length : Int),y) := by
    simp [atLast, atFirst, along, shift, Int.sub_eq_add_neg]
  have rewindSource : LeftTrack last (y+(offset 1 (-4)).val.2) digits := by
    simpa [Int.sub_eq_add_neg] using written
  have rewindBlank : InkDecimal.read last (-1) (y+(offset 1 (-4)).val.2) = none := by
    simpa [Int.sub_eq_add_neg] using (unchanged (-1) (y-4) (.inr (.inl (by omega)))).trans boundary
  obtain ⟨output, tail, rewound, rewindSafe, outputInk, point⟩ :=
    rewindLeft_confined_runs (offset 1 (-4)) rfl last y digits atEnd rewindSource rewindBlank region
      (fun u lo hi => by simpa [Int.sub_eq_add_neg] using targetSafe u (by omega) hi)
  obtain ⟨parts,safe⟩ := confinedThen copied rewound copiedSafe rewindSafe
  obtain ⟨ran,confined⟩ := confinedThen start parts startSafe safe
  refine ⟨output, steps++(work++tail), ran, confined, point, ?_, ?_⟩
  · intro i
    simpa [InkDecimal.read, outputInk] using written i
  · intro u v outside
    simpa [InkDecimal.read, outputInk] using unchanged u v outside

theorem copyUnread_runs (source : Offset limits) (different : offset 0 (-4) ≠ source)
    (sourceRow : source.val.2 ≠ -4) (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (0,y))
    (loaded : ∀ i : Nat, InkDecimal.read input (-2-(i : Int)+source.val.1) (y+source.val.2) =
      digits[i]?.map digitGlyph)
    (target : LeftTrack input (y-4) [])
    (boundary : InkDecimal.read input (-1) (y-4) = none) :
    ∃ output actions, Runs (copyUnread source different) input (output,true) actions ∧
      output.pos = (0,y) ∧ LeftTrack output (y-4) digits ∧
      ∀ u v, v ≠ y-4 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨output, actions, ran, _, pos, row, frame⟩ :=
    copyUnread_confined_runs source different sourceRow input y digits cursor loaded target boundary
      (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨output,actions,ran,pos,row,frame⟩

private theorem quotientTail_confined_runs (target : Offset limits) (different : target ≠ offset 0 4)
    (rowOffset : target.val.2 = -3) (input : Board limits) (y : Int) (processed : Nat)
    (quotient : List Digit) (fits : processed ≤ quotient.length)
    (cursor : input.pos = (-2-(processed : Int),y))
    (old : LeftTrack input (y+4) quotient)
    (oldBoundary : InkDecimal.read input (-1) (y+4) = none)
    (targetBlank : ∀ i : Nat, InkDecimal.read input (-2-(processed : Int)-(i : Int)+target.val.1)
      (y-3) = none)
    (region : Site → Prop)
    (sourceSafe : ∀ u, -2-(quotient.length : Int) ≤ u → u ≤ -1 → region (u,y+4))
    (targetSafe : ∀ i < quotient.length-processed,
      region (-2-(processed : Int)-(i : Int)+target.val.1,y-3)) :
    ∃ output actions, Runs (quotientTail target different) input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = (0,y) ∧
      (∀ i : Nat, InkDecimal.read output (-2-(processed : Int)-(i : Int)+target.val.1) (y-3) =
        (quotient.drop processed)[i]?.map digitGlyph) ∧
      ∀ u v, v ≠ y-3 ∨ -2-(processed : Int)+target.val.1 < u ∨
        u ≤ -2-(quotient.length : Int)+target.val.1 →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  let digits := quotient.drop processed
  have sourceDigits (i : Nat) : input.ink (shift (along input.pos west i) (offset 0 4).val) =
      digits[i]?.map digitGlyph := by
    have entry := old (processed+i)
    simpa [along, shift, cursor, InkDecimal.read, digits, List.getElem?_drop, Int.sub_eq_add_neg,
      Int.add_assoc, Int.neg_add] using entry
  have addressed (i : Nat) : shift (along input.pos west i) target.val =
      (-2-(processed : Int)-(i : Int)+target.val.1,y-3) := by
    simp [along, shift, cursor, rowOffset, Int.sub_eq_add_neg]
  have blankAt (i : Nat) (_ : i < digits.length) :
      input.ink (shift (along input.pos west i) target.val) = none := by
    rw [addressed]
    exact targetBlank i
  obtain ⟨last, actions, copied, copiedSafe, atEnd, written, frame⟩ :=
    transferRow_confined_runs (offset 0 4) target different west rfl (by simp [rowOffset])
      id input digits sourceDigits blankAt region
      (fun i hi => by
        rw [show shift (along input.pos west i) (offset 0 4).val =
            (-2-(processed : Int)-(i : Int),y+4) by simp [along,shift,cursor,Int.sub_eq_add_neg]]
        exact sourceSafe _ (by simp [digits] at hi; omega) (by omega))
      (fun i hi => by rw [addressed]; exact targetSafe i (by simpa [digits] using hi))
  have dropLength : digits.length = quotient.length - processed := List.length_drop
  have preserved (u v : Int) (outside : v ≠ y-3 ∨ -2-(processed : Int)+target.val.1 < u ∨
      u ≤ -2-(quotient.length : Int)+target.val.1) :
      InkDecimal.read last u v = InkDecimal.read input u v := by
    apply frame
    intro i within hit
    rw [addressed] at hit
    obtain ⟨hx, hy⟩ := Prod.mk.inj hit
    omega
  have landed : last.pos = (-2-(quotient.length : Int),y) := by
    rw [atEnd]
    simp only [along, cursor, shift, Int.mul_neg, Int.mul_one, Int.mul_zero,
      Int.add_zero, Prod.mk.injEq, and_true]
    omega
  have leftRow : LeftTrack last (y+(offset 1 4).val.2) quotient := by
    intro i
    rw [preserved _ _ (.inl (by change y + 4 ≠ y - 3; omega))]
    exact old i
  have delimiter : InkDecimal.read last (-1) (y+(offset 1 4).val.2) = none :=
    (preserved _ _ (.inl (by change y + 4 ≠ y - 3; omega))).trans oldBoundary
  obtain ⟨output, moves, rewound, rewindSafe, outputInk, atHead⟩ :=
    rewindLeft_confined_runs (offset 1 4) rfl last y quotient landed leftRow delimiter region
      (fun u lo hi => sourceSafe u (by omega) hi)
  obtain ⟨ran,confined⟩ := confinedThen copied rewound copiedSafe rewindSafe
  refine ⟨output, actions++moves, ran, confined, atHead, ?_, ?_⟩
  · intro i
    change output.ink _ = _
    rw [outputInk]
    by_cases inside : i < digits.length
    · simpa [addressed, Function.comp_def, digits] using written i inside
    · have none : digits[i]? = none := List.getElem?_eq_none (by omega)
      have unchanged := preserved (-2-(processed : Int)-(i : Int)+target.val.1) (y-3)
        (.inr (.inr (by omega)))
      change InkDecimal.read last _ (y-3) = digits[i]?.map digitGlyph
      rw [unchanged, targetBlank i, none]
      rfl
  · intro u v outside
    simpa [InkDecimal.read, outputInk] using preserved u v outside

private theorem quotientTail_runs (target : Offset limits) (different : target ≠ offset 0 4)
    (rowOffset : target.val.2 = -3) (input : Board limits) (y : Int) (processed : Nat)
    (quotient : List Digit) (fits : processed ≤ quotient.length)
    (cursor : input.pos = (-2-(processed : Int),y))
    (old : LeftTrack input (y+4) quotient)
    (oldBoundary : InkDecimal.read input (-1) (y+4) = none)
    (targetBlank : ∀ i : Nat, InkDecimal.read input (-2-(processed : Int)-(i : Int)+target.val.1)
      (y-3) = none) :
    ∃ output actions, Runs (quotientTail target different) input (output,true) actions ∧
      output.pos = (0,y) ∧
      (∀ i : Nat, InkDecimal.read output (-2-(processed : Int)-(i : Int)+target.val.1) (y-3) =
        (quotient.drop processed)[i]?.map digitGlyph) ∧
      ∀ u v, v ≠ y-3 ∨ -2-(processed : Int)+target.val.1 < u ∨
        u ≤ -2-(quotient.length : Int)+target.val.1 →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨output,actions,ran,_,pos,row,frame⟩ :=
    quotientTail_confined_runs target different rowOffset input y processed quotient fits
      cursor old oldBoundary targetBlank (fun _ => True) (fun _ _ _ => trivial) (fun _ _ => trivial)
  exact ⟨output,actions,ran,pos,row,frame⟩

private theorem stamp_runs (target : Offset limits) (digit : Digit) (input : Board limits)
    (blank : sample input target = none) :
    ∃ actions, Runs (stamp target digit) input (write input target (digitGlyph digit),true) actions := by
  let table : Table limits :=
    ⟨target, [], by simp, by simp, by decide, [(digitGlyph digit, [])], by decide +revert, by simp⟩
  have filled : fill table input = some (write input target (digitGlyph digit)) := by
    simp [fill, table, blank, unanimous, bind, Option.bind, pure, guard, write]
  exact ⟨[.lookup target [] (sample (write input target (digitGlyph digit)) target)],
    ⟨2, [lookup table], by simp [stamp, evaluate, table, filled, bind, Option.bind, pure]⟩⟩

private theorem stamp_confined_runs (target : Offset limits) (digit : Digit) (input : Board limits)
    (blank : sample input target = none) (region : Site → Prop)
    (inside : region (shift input.pos target.val)) :
    ∃ actions, Runs (stamp target digit) input (write input target (digitGlyph digit),true) actions ∧
      confines region input.pos actions := by
  obtain ⟨actions,ran⟩ := stamp_runs target digit input blank
  exact ⟨actions,ran,straightConfines (sites := [shift input.pos target.val]) rfl
    (fun u h => (List.mem_singleton.mp h).symm ▸ inside) ran⟩

/-- The quotient gains a new zero units digit as the next dividend digit comes down. -/
theorem bringQuotient_confined_runs (input : Board limits) (y : Int) (quotient : List Digit)
    (cursor : input.pos = (0,y))
    (old : LeftTrack input (y+4) quotient)
    (oldBoundary : InkDecimal.read input (-1) (y+4) = none)
    (blank : LeftTrack input (y-3) [])
    (region : Site → Prop)
    (oldSafe : ∀ u, -2-(quotient.length : Int) ≤ u → u ≤ -1 → region (u,y+4))
    (newSafe : ∀ u, -2-(quotient.length : Int) ≤ u → u ≤ -2 → region (u,y-3)) :
    ∃ output actions, Runs bringQuotient input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = (0,y) ∧ LeftTrack output (y-3) (0 :: quotient) ∧
      ∀ u v, v ≠ y-3 ∨ -2 < u ∨ u < -2-(quotient.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨start, moves, moved, movedSafe, ink, here⟩ := walkBy_confined_runs region west 2 input
  have atStart : start.pos = (-2,y) := by simp [here, cursor, shift]
  let seeded := write start (offset 0 (-3)) (digitGlyph 0)
  have sampled : sample start (offset 0 (-3)) = none := by
    simpa [sample, shift, atStart, ink, InkDecimal.read, Int.sub_eq_add_neg] using blank 0
  obtain ⟨seedActions, stamped, seedSafe⟩ := stamp_confined_runs (offset 0 (-3)) 0 start sampled region
    (by simpa [atStart,shift,Int.sub_eq_add_neg] using newSafe (-2) (by omega) (by omega))
  have seedEffect (u v : Int) : InkDecimal.read seeded u v =
      if (u,v) = (-2,y-3) then some (digitGlyph 0) else InkDecimal.read input u v := by
    simp [seeded, write, InkDecimal.read, shift, atStart, ink, Int.sub_eq_add_neg]
  have oldRow : LeftTrack seeded (y+4) quotient := by
    intro i
    simpa [seedEffect, show y+4 ≠ y-3 by omega] using old i
  have oldBlank : InkDecimal.read seeded (-1) (y+4) = none := by
    simpa [seedEffect] using oldBoundary
  have targetBlank (i : Nat) :
      InkDecimal.read seeded (-2-(0 : Int)-(i : Int)+(offset (-1) (-3)).val.1) (y-3) = none := by
    have different : -2-(0 : Int)-(i : Int)+(offset (-1) (-3)).val.1 ≠ -2 := by
      change -2-0-(i : Int)+(-1) ≠ -2
      omega
    have atNext : -2-(0 : Int)-(i : Int)+(offset (-1) (-3)).val.1 = -2-((i+1 : Nat) : Int) := by
      change -2-0-(i : Int)+(-1) = _
      omega
    rw [seedEffect, ite_eq_right (fun hit => different (congrArg Prod.fst hit)), atNext]
    exact blank (i+1)
  obtain ⟨output, actions, ran, tailSafe, endpoint, copied, frame⟩ :=
    quotientTail_confined_runs (offset (-1) (-3)) (by decide) rfl seeded y 0 quotient
      (Nat.zero_le _) (show seeded.pos = (-2-(0 : Int),y) by simpa [seeded, write] using atStart)
      oldRow oldBlank targetBlank region oldSafe
      (fun i hi => newSafe _ (by change -2-((quotient.length : Int)) ≤ -2-0-i+(-1); omega)
        (by change -2-0-(i : Int)+(-1) ≤ -2; omega))
  obtain ⟨seedRan, safe⟩ := confinedThen stamped ran seedSafe tailSafe
  obtain ⟨total, confined⟩ := confinedThen moved seedRan movedSafe safe
  refine ⟨output, moves++(seedActions++actions), total, confined, endpoint, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      have held := frame (-2) (y-3) (.inr (.inl (by decide)))
      simpa [seedEffect] using held
    | succ i =>
      have address : -2-(0 : Int)-(i : Int)+(offset (-1) (-3)).val.1 =
          -2 - ((i+1 : Nat) : Int) := by change -2-0-(i : Int)+(-1) = _; omega
      have result := copied i
      change InkDecimal.read output (-2-(0 : Int)-(i : Int)+(offset (-1) (-3)).val.1) (y-3) = _ at result
      rw [address] at result
      exact result
  · intro u v outside
    have copyOff : v ≠ y-3 ∨ -2-(0 : Int)+(offset (-1) (-3)).val.1 < u ∨
        u ≤ -2-(quotient.length : Int)+(offset (-1) (-3)).val.1 := by
      change v ≠ y-3 ∨ -3 < u ∨ u ≤ -2-(quotient.length : Int)+(-1)
      omega
    have seedOff : (u,v) ≠ (-2,y-3) := by
      intro atSeed
      have ⟨hx,hy⟩ := Prod.mk.inj atSeed
      omega
    rw [frame u v copyOff, seedEffect, ite_eq_right seedOff]


theorem bringQuotient_runs (input : Board limits) (y : Int) (quotient : List Digit)
    (cursor : input.pos = (0,y))
    (old : LeftTrack input (y+4) quotient)
    (oldBoundary : InkDecimal.read input (-1) (y+4) = none)
    (blank : LeftTrack input (y-3) []) :
    ∃ output actions, Runs bringQuotient input (output,true) actions ∧
      output.pos = (0,y) ∧ LeftTrack output (y-3) (0 :: quotient) ∧
      ∀ u v, v ≠ y-3 ∨ -2 < u ∨ u < -2-(quotient.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨out,acts,ran,_,pos,row,frame⟩ :=
    bringQuotient_confined_runs input y quotient cursor old oldBoundary blank (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨out,acts,ran,pos,row,frame⟩

/-- Carry the quotient to the next trial, updating its units digit alone. -/
theorem copyQuotient_confined_runs (transform : Digit → Digit) (input : Board limits) (y : Int)
    (digit : Digit) (higher : List Digit)
    (cursor : input.pos = (0,y))
    (old : LeftTrack input (y+4) (digit :: higher))
    (oldBoundary : InkDecimal.read input (-1) (y+4) = none)
    (blank : LeftTrack input (y-3) [])
    (region : Site → Prop)
    (oldSafe : ∀ u, -3-(higher.length : Int) ≤ u → u ≤ -1 → region (u,y+4))
    (newSafe : ∀ u, -2-(higher.length : Int) ≤ u → u ≤ -2 → region (u,y-3)) :
    ∃ output actions, Runs (copyQuotient transform) input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = (0,y) ∧ LeftTrack output (y-3) (transform digit :: higher) ∧
      ∀ u v, v ≠ y-3 ∨ -2 < u ∨ u < -2-((higher.length : Int)) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨start, moves, moved, movedSafe, ink, here⟩ := walkBy_confined_runs region west 2 input
  have atStart : start.pos = (-2,y) := by simp [here, cursor, shift]
  let updated := write start (offset 0 (-3)) (digitGlyph (transform digit))
  have loaded : sample start (offset 0 4) = some (digitGlyph digit) := by
    simpa [sample, shift, atStart, ink, InkDecimal.read] using old 0
  have sampled : sample start (offset 0 (-3)) = none := by
    simpa [sample, shift, atStart, ink, InkDecimal.read, Int.sub_eq_add_neg] using blank 0
  obtain ⟨headActions, copiedHead⟩ :=
    transfer_runs (offset 0 4) (offset 0 (-3)) (by decide) transform start digit loaded sampled
  have headSafe : confines region start.pos headActions := by
    apply straightConfines (sites := [(-2,y-3),(-2,y+4)]) _ _ copiedHead
    · rw [atStart]
      change some [((-2 : Int)+0,y+(-3)),((-2 : Int)+0,y+4)] = _
      simp [Int.sub_eq_add_neg]
    · intro u mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h | h <;> subst u
      · exact newSafe _ (by omega) (by omega)
      · exact oldSafe _ (by omega) (by omega)
  obtain ⟨next, one, movedAgain, oneSafe, _, nextPos⟩ :=
    walkBy_confined_runs region west 1 updated
  have effect (u v : Int) : InkDecimal.read next u v =
      if (u,v) = (-2,y-3) then some (digitGlyph (transform digit)) else InkDecimal.read input u v := by
    simp [show next.ink = updated.ink from ‹next.ink = updated.ink›, updated, write, InkDecimal.read, shift, atStart, ink, Int.sub_eq_add_neg]
  have oldRow : LeftTrack next (y+4) (digit :: higher) := by
    intro i
    simpa [effect, show y+4 ≠ y-3 by omega] using old i
  have oldBlank : InkDecimal.read next (-1) (y+4) = none := by
    simpa [effect] using oldBoundary
  have atNext : next.pos = (-2-((1 : Nat) : Int),y) := by
    simp [nextPos, updated, write, shift, atStart]
  have address (i : Nat) : -2-((1 : Nat) : Int)-(i : Int)+(offset 0 (-3)).val.1 =
      -2-((i+1 : Nat) : Int) := by
    change -2-1-(i : Int)+0 = _
    omega
  have targetBlank (i : Nat) :
      InkDecimal.read next (-2-((1 : Nat) : Int)-(i : Int)+(offset 0 (-3)).val.1) (y-3) = none := by
    rw [address, effect]
    have different : -2-((i+1 : Nat) : Int) ≠ -2 := by omega
    rw [ite_eq_right (fun hit => different (congrArg Prod.fst hit))]
    exact blank (i+1)
  obtain ⟨output, actions, ran, tailSafe, endpoint, copied, frame⟩ :=
    quotientTail_confined_runs (offset 0 (-3)) (by decide) rfl next y 1 (digit :: higher)
      (by simp) atNext oldRow oldBlank targetBlank region
      (fun u lo hi => oldSafe u (by simp at lo; omega) hi)
      (fun i hi => by
        apply newSafe
        · change -2-(higher.length : Int) ≤ -2-1-(i : Int)+0
          simp at hi
          omega
        · change -2-1-(i : Int)+0 ≤ -2
          omega)
  obtain ⟨oneRan, safeOne⟩ := confinedThen movedAgain ran oneSafe tailSafe
  obtain ⟨firstRan, safeFirst⟩ := confinedThen copiedHead oneRan headSafe safeOne
  obtain ⟨total, confined⟩ := confinedThen moved firstRan movedSafe safeFirst
  refine ⟨output, moves++(headActions++(one++actions)), total, confined, endpoint, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      have held := frame (-2) (y-3) (.inr (.inl (by decide)))
      simpa [effect] using held
    | succ i =>
      have result := copied i
      rw [address] at result
      exact result
  · intro u v outside
    have copyOff : v ≠ y-3 ∨ -2-((1 : Nat) : Int)+(offset 0 (-3)).val.1 < u ∨
        u ≤ -2-((digit :: higher).length : Int)+(offset 0 (-3)).val.1 := by
      simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int]
      change v ≠ y-3 ∨ -3 < u ∨ u ≤ -2-((higher.length : Int)+1)+0
      omega
    have headOff : (u,v) ≠ (-2,y-3) := by
      intro atHead
      have ⟨hx,hy⟩ := Prod.mk.inj atHead
      omega
    rw [frame u v copyOff, effect, ite_eq_right headOff]


theorem copyQuotient_runs (transform : Digit → Digit) (input : Board limits) (y : Int)
    (digit : Digit) (higher : List Digit)
    (cursor : input.pos = (0,y))
    (old : LeftTrack input (y+4) (digit :: higher))
    (oldBoundary : InkDecimal.read input (-1) (y+4) = none)
    (blank : LeftTrack input (y-3) []) :
    ∃ output actions, Runs (copyQuotient transform) input (output,true) actions ∧
      output.pos = (0,y) ∧ LeftTrack output (y-3) (transform digit :: higher) ∧
      ∀ u v, v ≠ y-3 ∨ -2 < u ∨ u < -2-((higher.length : Int)) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨out,acts,ran,_,pos,row,frame⟩ :=
    copyQuotient_confined_runs transform input y digit higher cursor old oldBoundary blank (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨out,acts,ran,pos,row,frame⟩

/-- Bring-down shifts the right-hand track and fills its units from the unread dividend. -/
theorem bringRight_confined_runs (input : Board limits) (y : Int) (digit divisor : Digit) (higher : Columns)
    (cursor : input.pos = ((((digit,divisor) :: higher).length : Int),y))
    (bring : InkDecimal.read input (-2) (y+4) = some (digitGlyph digit))
    (westBlank : InkDecimal.read input (-1) (y+2) = none)
    (remainders : ∀ i : Nat, i < higher.length →
      InkDecimal.read input i (y+4) = higher[i]?.map (digitGlyph ∘ Prod.fst))
    (divisors : ∀ i : Nat,
      InkDecimal.read input i (y+2) = ((digit,divisor) :: higher)[i]?.map (digitGlyph ∘ Prod.snd))
    (freshRem : ∀ i : Nat, i ≤ higher.length → InkDecimal.read input i (y-3) = none)
    (freshDivisor : ∀ i : Nat, i ≤ higher.length → InkDecimal.read input i (y-5) = none)
    (region : Site → Prop)
    (source : ∀ u, -2 ≤ u → u ≤ (higher.length : Int) → region (u,y+4))
    (guideSafe : ∀ u, -1 ≤ u → u ≤ (higher.length : Int) → region (u,y+2))
    (target : ∀ u, 0 ≤ u → u ≤ (higher.length : Int) → region (u,y-3) ∧ region (u,y-5)) :
    ∃ output actions, Runs bringRight input (output,true) actions ∧ confines region input.pos actions ∧ output.pos = (0,y) ∧
      (∀ i : Nat, i ≤ higher.length →
        InkDecimal.read output i (y-3) = ((digit,divisor) :: higher)[i]?.map (digitGlyph ∘ Prod.fst) ∧
        InkDecimal.read output i (y-5) = ((digit,divisor) :: higher)[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      ∀ u v, (v ≠ y-3 ∧ v ≠ y-5) ∨ u < 0 ∨ ((higher.length : Int) + 1) ≤ u →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  have atRight : input.pos = (1 + (higher.length : Int),y) := by
    simpa [Int.add_comm] using cursor
  have guide (i : Nat) (within : i ≤ higher.length) :
      (InkDecimal.read input (1+(i : Int)+(offset (-2) 2).val.1) (y+(offset (-2) 2).val.2)).isSome =
        decide (0 < i) := by
    cases i with
    | zero => simpa using westBlank
    | succ i =>
      have location : 1+((i+1 : Nat) : Int)+(offset (-2) 2).val.1 = i := by
        change 1 + ((i+1 : Nat) : Int)+(-2) = _
        omega
      have occupied : i < ((digit,divisor) :: higher).length := by simp; omega
      rw [location, divisors i, List.getElem?_eq_getElem occupied]
      simp
  obtain ⟨partialBoard, actions, ran, copiedSafe, atBottom, written, frame⟩ :=
    copyRight_confined_runs (offset (-1) 4) (by decide) (offset (-2) 2) (by decide) (by decide)
      (by decide) (by decide) input 1 y higher atRight guide
      (fun i inside => by
        have location : (1 : Int)+(i : Int)+(offset (-1) 4).val.1 = i := by
          change 1 + (i : Int) + (-1) = _
          omega
        simpa [location] using remainders i inside)
      (fun i _ => by simpa [Int.add_comm] using divisors (i+1))
      (fun i inside => by simpa [Int.add_comm] using freshRem (i+1) (by omega))
      (fun i inside => by simpa [Int.add_comm] using freshDivisor (i+1) (by omega))
      region
      (fun i hi => by
        change region (1+(i : Int)+(-2),y+2)
        exact guideSafe _ (by omega) (by omega))
      (fun i hi => by
        change (region (1+(i : Int)+(-1),y+4) ∧ region (1+(i : Int),y+2)) ∧
          region (1+(i : Int),y-3) ∧ region (1+(i : Int),y-5)
        exact ⟨⟨source _ (by omega) (by omega), guideSafe _ (by omega) (by omega)⟩,
          target _ (by omega) (by omega)⟩)
  have atDigit : InkDecimal.read partialBoard (0+(offset (-2) 4).val.1)
        (y+(offset (-2) 4).val.2) = some (digitGlyph digit) := by
    rw [frame _ _ (.inl (by change y+4 ≠ y-3 ∧ y+4 ≠ y-5; omega))]
    exact bring
  have atDivisor : InkDecimal.read partialBoard 0 (y+2) = some (digitGlyph divisor) := by
    rw [frame _ _ (.inl (by omega))]
    exact divisors 0
  obtain ⟨output, tail, next, endpoint, effect⟩ := copy_pair_runs (offset (-2) 4) (by decide)
    partialBoard 0 y digit divisor atBottom atDigit atDivisor
    ((frame _ _ (.inr (.inl (by decide)))).trans (freshRem 0 (by omega)))
    ((frame _ _ (.inr (.inl (by decide)))).trans (freshDivisor 0 (by omega)))
  have emptySafe := copyPair_confines region (offset (-2) 4) (by decide) partialBoard output 0 y
    atBottom tail next
    (by simpa using And.intro (source (-2) (by omega) (by omega)) (guideSafe 0 (by omega) (by omega)))
    (target 0 (by omega) (by omega))
  obtain ⟨ran,confined⟩ := confinedThen ran next copiedSafe emptySafe
  refine ⟨output, actions++tail, ran, confined, endpoint, ?_, ?_⟩
  · intro i inside
    cases i with
    | zero => simp [effect, show y-5 ≠ y-3 by omega]
    | succ i =>
      have bounds : i < higher.length := by omega
      have location : ((i+1 : Nat) : Int) = 1 + (i : Int) := by omega
      have different : (1 : Int)+(i : Int) ≠ 0 := by omega
      simpa [effect, location, different] using (written i bounds)
  · intro u v outside
    have noRem : (u,v) ≠ (0,y-3) := by
      intro hit
      have ⟨hx,hy⟩ := Prod.mk.inj hit
      omega
    have noDiv : (u,v) ≠ (0,y-5) := by
      intro hit
      have ⟨hx,hy⟩ := Prod.mk.inj hit
      omega
    rw [effect, ite_eq_right noRem, ite_eq_right noDiv]
    apply frame
    omega


theorem bringRight_runs (input : Board limits) (y : Int) (digit divisor : Digit) (higher : Columns)
    (cursor : input.pos = ((((digit,divisor) :: higher).length : Int),y))
    (bring : InkDecimal.read input (-2) (y+4) = some (digitGlyph digit))
    (westBlank : InkDecimal.read input (-1) (y+2) = none)
    (remainders : ∀ i : Nat, i < higher.length →
      InkDecimal.read input i (y+4) = higher[i]?.map (digitGlyph ∘ Prod.fst))
    (divisors : ∀ i : Nat,
      InkDecimal.read input i (y+2) = ((digit,divisor) :: higher)[i]?.map (digitGlyph ∘ Prod.snd))
    (freshRem : ∀ i : Nat, i ≤ higher.length → InkDecimal.read input i (y-3) = none)
    (freshDivisor : ∀ i : Nat, i ≤ higher.length → InkDecimal.read input i (y-5) = none) :
    ∃ output actions, Runs bringRight input (output,true) actions ∧ output.pos = (0,y) ∧
      (∀ i : Nat, i ≤ higher.length →
        InkDecimal.read output i (y-3) = ((digit,divisor) :: higher)[i]?.map (digitGlyph ∘ Prod.fst) ∧
        InkDecimal.read output i (y-5) = ((digit,divisor) :: higher)[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      ∀ u v, (v ≠ y-3 ∧ v ≠ y-5) ∨ u < 0 ∨ ((higher.length : Int) + 1) ≤ u →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨output,actions,ran,_,pos,written,frame⟩ :=
    bringRight_confined_runs input y digit divisor higher cursor bring westBlank remainders divisors
      freshRem freshDivisor (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => ⟨trivial,trivial⟩)
  exact ⟨output,actions,ran,pos,written,frame⟩

/-- Positions set aside for operands, quotient, and the continuation mark. -/
def BandSlots (y : Int) (width : Nat) (u v : Int) : Prop :=
  (v = y ∧ (u < 0 ∨ u < (width : Int))) ∨
    (v = y-2 ∧ 0 ≤ u ∧ u < (width : Int)) ∨ (v = y+1 ∧ u ≤ -2)

/-- A division band amid arbitrary older ink above its scratch area. -/
structure Band (board : Board limits) (y : Int) (columns : Columns) (digits quotient : List Digit)
    (enabled : Bool) : Prop where
  cursor : board.pos = (0,y)
  remainder : ∀ i : Nat, InkDecimal.read board i y = columns[i]?.map (digitGlyph ∘ Prod.fst)
  divisor : ∀ i : Nat, InkDecimal.read board i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd)
  unreadTrack : LeftTrack board y digits
  quotientTrack : LeftTrack board (y+1) quotient
  flagMark : InkDecimal.read board (-1) y = if enabled then some (digitGlyph 1) else none
  blank : ∀ u v, v ≤ y+4 → ¬ BandSlots y columns.length u v → InkDecimal.read board u v = none

/-- A division band depends only on its cursor and on reads at or below its upper edge. -/
theorem Band.on_worksheet {reference original : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool}
    (ready : Band reference y columns digits quotient enabled)
    (cursor : original.pos = reference.pos)
    (workspace : ∀ u v : Int, v ≤ y+4 → InkDecimal.read original u v = InkDecimal.read reference u v) :
    Band original y columns digits quotient enabled := by
  refine ⟨cursor.trans ready.cursor, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [workspace _ _ (by omega)]
    exact ready.remainder i
  · intro i
    rw [workspace _ _ (by omega)]
    exact ready.divisor i
  · intro i
    change InkDecimal.read original (-2-(i : Int)) y = _
    rw [workspace _ _ (by omega)]
    exact ready.unreadTrack i
  · intro i
    change InkDecimal.read original (-2-(i : Int)) (y+1) = _
    rw [workspace _ _ (by omega)]
    exact ready.quotientTrack i
  · rw [workspace _ _ (by omega)]
    exact ready.flagMark
  · intro u v high outside
    rw [workspace _ _ high]
    exact ready.blank u v high outside

/-- The inner guard reads only the continuation mark. -/
theorem Band.sees_flag {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool} (ready : Band board y columns digits quotient enabled) :
    sees board (.occupied flag) = enabled := by
  change (InkDecimal.read board _ _).isSome = _
  rw [ready.cursor]
  cases enabled <;> simpa using congrArg Option.isSome ready.flagMark

/-- The outer guard reads only whether any dividend digit remains. -/
theorem Band.sees_unread {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool} (ready : Band board y columns digits quotient enabled) :
    sees board (.occupied unread) = !digits.isEmpty := by
  change (InkDecimal.read board _ _).isSome = _
  rw [ready.cursor]
  have lead := ready.unreadTrack 0
  cases digits <;> simpa using congrArg Option.isSome lead

private theorem finishBand_confined_runs (enable : Bool) (input : Board limits) (y : Int)
    (cursor : input.pos = (0,y-3))
    (blank : InkDecimal.read input (-1) (y-7) = none)
    (region : Site → Prop) (allowed : enable = true → region (-1,y-7)) :
    ∃ output actions, Runs (finishBand enable) input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = (0,y-7) ∧
      ∀ u v, InkDecimal.read output u v =
        if enable && decide ((u,v) = (-1,y-7)) then some (digitGlyph 1) else InkDecimal.read input u v := by
  obtain ⟨atEnd, moves, walked, movedSafe, ink, endpoint⟩ := walkBy_confined_runs region south 4 input
  have here : atEnd.pos = (0,y-7) := by
    simp [endpoint, cursor, shift]
    omega
  cases enable with
  | false =>
    exact ⟨atEnd, moves, by exact walked, movedSafe, here,
      fun u v => by simp [InkDecimal.read, ink]⟩
  | true =>
    have fresh : sample atEnd flag = none := by
      simpa [sample, shift, here, ink, InkDecimal.read] using blank
    obtain ⟨marks, stamped, markSafe⟩ := stamp_confined_runs flag 1 atEnd fresh region
      (by simpa [here,shift] using allowed rfl)
    obtain ⟨ran,confined⟩ := confinedThen walked stamped movedSafe markSafe
    refine ⟨write atEnd flag (digitGlyph 1), moves++marks, ran, confined, here, ?_⟩
    intro u v
    simp [write, InkDecimal.read, shift, here, ink]


private theorem finishBand_runs (enable : Bool) (input : Board limits) (y : Int)
    (cursor : input.pos = (0,y-3))
    (blank : InkDecimal.read input (-1) (y-7) = none) :
    ∃ output actions, Runs (finishBand enable) input (output,true) actions ∧
      output.pos = (0,y-7) ∧
      ∀ u v, InkDecimal.read output u v =
        if enable && decide ((u,v) = (-1,y-7)) then some (digitGlyph 1) else InkDecimal.read input u v := by
  obtain ⟨output,actions,ran,_,pos,frame⟩ :=
    finishBand_confined_runs enable input y cursor blank (fun _ => True) (fun _ => trivial)
  exact ⟨output,actions,ran,pos,frame⟩

private def RightBand (board : Board limits) (y : Int) (columns : Columns) : Prop :=
  (∀ i : Nat, InkDecimal.read board i y = columns[i]?.map (digitGlyph ∘ Prod.fst)) ∧
  (∀ i : Nat, InkDecimal.read board i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd)) ∧
  (∀ u v, v ≤ y+4 →
    ¬ ((v = y ∨ v = y-2) ∧ 0 ≤ u ∧ u < (columns.length : Int)) →
    InkDecimal.read board u v = none)

/-- No new high-valued glyph is placed in the divider's left separator column. -/
def HighMargin (input output : Board limits) : Prop :=
  ∀ v glyph, 10 ≤ glyph.val →
    InkDecimal.read output (-1) v = some glyph → InkDecimal.read input (-1) v = some glyph

theorem HighMargin.trans {input middle output : Board limits}
    (first : HighMargin input middle) (second : HighMargin middle output) :
    HighMargin input output :=
  fun v glyph high stored => first v glyph high (second v glyph high stored)

private theorem finishTracks_confined_runs (unreadSource : Offset limits)
    (different : offset 0 (-4) ≠ unreadSource) (sourceRow : unreadSource.val.2 = 3)
    (quotientCode : Code limits) (enable : Bool) (input : Board limits) (y : Int)
    (columns : Columns) (remaining oldQuotient newQuotient : List Digit)
    (cursor : input.pos = (0,y-4)) (right : RightBand input (y-7) columns)
    (unreadDigits : ∀ i : Nat,
      InkDecimal.read input (-2-(i : Int)+unreadSource.val.1) y = remaining[i]?.map digitGlyph)
    (quotientDigits : LeftTrack input (y+1) oldQuotient)
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (region : Site → Prop)
    (unreadSafe : ∀ i ≤ remaining.length, region (-2-(i : Int)+unreadSource.val.1,y))
    (unreadTarget : ∀ u, -2-(remaining.length : Int) ≤ u → u ≤ -1 → region (u,y-7))
    (flagSafe : enable = true → region (-1,y-7))
    (quotientRuns : ∀ board : Board limits, board.pos = (0,y-3) →
      LeftTrack board (y+1) oldQuotient → InkDecimal.read board (-1) (y+1) = none →
      LeftTrack board (y-6) [] → ∃ output actions, Runs quotientCode board (output,true) actions ∧
        confines region board.pos actions ∧ output.pos = (0,y-3) ∧ LeftTrack output (y-6) newQuotient ∧
        ∀ u v, v ≠ y-6 ∨ -2 < u → InkDecimal.read output u v = InkDecimal.read board u v) :
    ∃ output actions, Runs (finishTracks unreadSource different quotientCode enable) input
      (output,true) actions ∧ confines region input.pos actions ∧ Band output (y-7) columns remaining newQuotient enable ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  let atUnread := moveBy north input
  have northRun : Runs (.move north .stop) input (atUnread,true) [.move north] :=
    ⟨2, [Ink.walk], rfl⟩
  have northSafe : confines (bound := limits) region input.pos [.move north] :=
    ⟨fun _ h => by simp [observedAt] at h,trivial⟩
  have firstPos : atUnread.pos = (0,y-3) := by
    simp [atUnread, moveBy, shift, cursor]
    omega
  have unreadSourceReady (i : Nat) :
      InkDecimal.read atUnread (-2-(i : Int)+unreadSource.val.1) (y-3+unreadSource.val.2) =
        remaining[i]?.map digitGlyph := by
    simpa [atUnread, moveBy, InkDecimal.read, sourceRow, show y-3+3=y by omega] using unreadDigits i
  have unreadBlank : LeftTrack atUnread (y-3-4) [] := by
    intro i
    exact right.2.2 _ _ (by omega) (by omega)
  have unreadBoundary : InkDecimal.read atUnread (-1) (y-3-4) = none := by
    exact right.2.2 _ _ (by omega) (by omega)
  obtain ⟨withUnread, readActions, unreadRan, unreadObserved, atHead, unreadCopied, unreadFrame⟩ :=
    copyUnread_confined_runs unreadSource different (by rw [sourceRow]; decide) atUnread (y-3) remaining
      firstPos unreadSourceReady unreadBlank unreadBoundary region
      (fun i within => by simpa [sourceRow,show y-3+3=y by omega] using unreadSafe i within)
      (fun u lo hi => by simpa [show y-3-4=y-7 by omega] using unreadTarget u lo hi)
  have oldTrack : LeftTrack withUnread (y+1) oldQuotient := by
    intro i
    rw [unreadFrame _ _ (.inl (by omega))]
    exact quotientDigits i
  have oldBoundary : InkDecimal.read withUnread (-1) (y+1) = none := by
    rw [unreadFrame _ _ (.inl (by omega))]
    exact quotientBoundary
  have blankQuotient : LeftTrack withUnread (y-6) [] := by
    intro i
    rw [unreadFrame _ _ (.inl (by omega))]
    exact right.2.2 _ _ (by omega) (by omega)
  obtain ⟨withQuotient, quoteActions, quoteRan, quoteObserved, atQuote, quotientCopied, quoteFrame⟩ :=
    quotientRuns withUnread atHead oldTrack oldBoundary blankQuotient
  have blankMark : InkDecimal.read withQuotient (-1) (y-7) = none := by
    rw [quoteFrame _ _ (.inl (by omega)), unreadFrame _ _ (.inr (.inl (by decide)))]
    exact right.2.2 _ _ (by omega) (by omega)
  obtain ⟨output, tail, marked, markedSafe, finalPos, markEffect⟩ :=
    finishBand_confined_runs enable withQuotient y atQuote blankMark region flagSafe
  obtain ⟨writes,writesSafe⟩ := confinedThen quoteRan marked quoteObserved markedSafe
  obtain ⟨copied,copiedSafe⟩ := confinedThen unreadRan writes unreadObserved writesSafe
  obtain ⟨ran,observed⟩ := confinedThen northRun copied northSafe copiedSafe
  have noFlag (u v : Int) (away : (u,v) ≠ (-1,y-7)) :
      InkDecimal.read output u v = InkDecimal.read withQuotient u v := by
    simp [markEffect, away]
  refine ⟨output, [Action.move north]++(readActions++(quoteActions++tail)), ran, observed, ⟨finalPos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [noFlag _ _ (by simp), quoteFrame _ _ (.inl (by omega)),
      unreadFrame _ _ (.inr (.inl (by omega)))]
    exact right.1 i
  · intro i
    rw [noFlag _ _ (by simp), quoteFrame _ _ (.inl (by omega)),
      unreadFrame _ _ (.inl (by omega))]
    exact right.2.1 i
  · intro i
    have address : -2-(i : Int) ≠ -1 := by omega
    rw [noFlag _ _ (by simp [address]), quoteFrame _ _ (.inl (by omega))]
    simpa [show y-3-4 = y-7 by omega] using unreadCopied i
  · intro i
    have row : y-7+1 = y-6 := by omega
    rw [row, noFlag _ _ (by simp)]
    exact quotientCopied i
  · simp [markEffect, blankMark]
  · intro u v below outside
    have neither : v ≠ y-6 ∨ -2 < u := by
      simp only [BandSlots] at outside
      omega
    have unreadOutside : v ≠ y-3-4 ∨ -2 < u ∨ u ≤ -2-(remaining.length : Int) := by
      simp only [BandSlots] at outside
      omega
    have offMark : (u,v) ≠ (-1,y-7) := by
      intro hit
      have ⟨hx,hy⟩ := Prod.mk.inj hit
      simp only [BandSlots] at outside
      omega
    rw [noFlag _ _ offMark, quoteFrame _ _ neither, unreadFrame _ _ unreadOutside]
    apply right.2.2 _ _ below
    simp only [BandSlots] at outside
    omega


  · intro u v above
    rw [noFlag _ _ (by intro hit; have := congrArg Prod.snd hit; simp at this; omega),
      quoteFrame _ _ (.inl (by omega)), unreadFrame _ _ (.inl (by omega))]
    rfl

  · intro v glyph high stored
    rw [markEffect] at stored
    split at stored
    · have equals := congrArg Fin.val (Option.some.inj stored)
      change 1 = glyph.val at equals
      omega
    · rw [quoteFrame _ _ (.inr (by decide)), unreadFrame _ _ (.inr (.inl (by decide)))] at stored
      exact stored

private theorem finishTracks_runs (unreadSource : Offset limits)
    (different : offset 0 (-4) ≠ unreadSource) (sourceRow : unreadSource.val.2 = 3)
    (quotientCode : Code limits) (enable : Bool) (input : Board limits) (y : Int)
    (columns : Columns) (remaining oldQuotient newQuotient : List Digit)
    (cursor : input.pos = (0,y-4)) (right : RightBand input (y-7) columns)
    (unreadDigits : ∀ i : Nat,
      InkDecimal.read input (-2-(i : Int)+unreadSource.val.1) y = remaining[i]?.map digitGlyph)
    (quotientDigits : LeftTrack input (y+1) oldQuotient)
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (quotientRuns : ∀ board : Board limits, board.pos = (0,y-3) →
      LeftTrack board (y+1) oldQuotient → InkDecimal.read board (-1) (y+1) = none →
      LeftTrack board (y-6) [] → ∃ output actions, Runs quotientCode board (output,true) actions ∧
        output.pos = (0,y-3) ∧ LeftTrack output (y-6) newQuotient ∧
        ∀ u v, v ≠ y-6 ∨ -2 < u → InkDecimal.read output u v = InkDecimal.read board u v) :
    ∃ output actions, Runs (finishTracks unreadSource different quotientCode enable) input
      (output,true) actions ∧ Band output (y-7) columns remaining newQuotient enable ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  obtain ⟨output,actions,ran,_,band,frame,margin⟩ :=
    finishTracks_confined_runs unreadSource different sourceRow quotientCode enable input y columns
      remaining oldQuotient newQuotient cursor right unreadDigits quotientDigits quotientBoundary
      (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial)
      (fun board pos row boundary blank => by
        obtain ⟨out,acts,ran,pos,stored,frame⟩ := quotientRuns board pos row boundary blank
        exact ⟨out,acts,ran,confines_all board.pos acts,
          pos,stored,frame⟩)
  exact ⟨output,actions,ran,band,frame,margin⟩

/-- Decimal alignment after bringing a digit into the units place. The fixed width
allows one extra high place, so a legitimate trial never loses a nonzero digit. -/
def bringColumns (digit : Digit) : Columns → Columns
  | [] => []
  | (head, divisor) :: rest => (digit, divisor) :: bringColumns head rest

@[simp] theorem bringColumns_length (digit : Digit) (columns : Columns) :
    (bringColumns digit columns).length = columns.length := by
  induction columns generalizing digit <;> simp_all [bringColumns]

theorem bringColumns_right (digit : Digit) (columns : Columns) (i : Nat) :
    (bringColumns digit columns)[i]?.map Prod.snd = columns[i]?.map Prod.snd := by
  induction columns generalizing digit i with
  | nil => simp [bringColumns]
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih head.1 i

theorem bringColumns_left (digit : Digit) (columns : Columns) (i : Nat)
    (inside : i + 1 < columns.length) :
    (bringColumns digit columns)[i+1]?.map Prod.fst = columns[i]?.map Prod.fst := by
  induction columns generalizing digit i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero =>
      cases tail <;> simp_all [bringColumns]
    | succ i =>
      apply ih
      simpa using inside

private theorem rightBand_from_copy (input output : Board limits) (y : Int) (columns : Columns)
    (fresh : ∀ u v, v ≤ y-3 → InkDecimal.read input u v = none)
    (written : ∀ i : Nat, i < columns.length →
      InkDecimal.read output i (y-7) = columns[i]?.map (digitGlyph ∘ Prod.fst) ∧
      InkDecimal.read output i (y-9) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (preserved : ∀ u v, (v ≠ y-7 ∧ v ≠ y-9) ∨ u < 0 ∨ (columns.length : Int) ≤ u →
      InkDecimal.read output u v = InkDecimal.read input u v) :
    RightBand output (y-7) columns := by
  have divisorRow : y-7-2 = y-9 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases inside : i < columns.length
    · exact (written i inside).1
    · have getNone : columns[i]? = none := List.getElem?_eq_none (by omega)
      rw [getNone, preserved _ _ (.inr (.inr (by omega))), fresh _ _ (by omega)]
      rfl
  · intro i
    rw [divisorRow]
    by_cases inside : i < columns.length
    · exact (written i inside).2
    · have getNone : columns[i]? = none := List.getElem?_eq_none (by omega)
      rw [getNone, preserved _ _ (.inr (.inr (by omega))), fresh _ _ (by omega)]
      rfl
  · intro u v below outside
    rw [divisorRow] at outside
    rw [preserved _ _ (by omega), fresh _ _ (by omega)]

private theorem Band.blank_below {input : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enable : Bool} (ready : Band input y columns digits quotient enable)
    (u v : Int) (below : v ≤ y-3) : InkDecimal.read input u v = none :=
  ready.blank u v (by omega) (by unfold BandSlots; omega)

theorem Band.scanRight_confined_runs {input : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enable : Bool} (ready : Band input y columns digits quotient enable)
    (region : Site → Prop) (safe : ∀ u, 0 ≤ u → u ≤ (columns.length : Int) → region (u,y)) :
    ∃ output actions, Runs scanRight input (output,true) actions ∧
      confines region input.pos actions ∧ output.pos = ((columns.length : Int),y) ∧ output.ink = input.ink := by
  have signals (i : Nat) (_ : i ≤ columns.length) :
      sees { input with pos := along input.pos east i } hasColumn = decide (i < columns.length) := by
    change (InkDecimal.read input _ _).isSome = _
    have atCol : along input.pos east i = ((i : Int),y) := by simp [along, ready.cursor, shift]
    rw [atCol]
    simp only [Int.add_zero, ready.remainder]
    by_cases inside : i < columns.length
    · simp [inside]
    · simp [inside]
  obtain ⟨output, actions, ran, confined, ink, endpoint⟩ :=
    scan_confined_runs hasColumn east input columns.length signals region (fun i hi => by
      simpa [sensorPort,along,shift,ready.cursor] using safe i (by omega) (by omega))
  exact ⟨output, actions, ran, confined, by simp [endpoint, along, ready.cursor, shift], ink⟩


theorem Band.scanRight_runs {input : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enable : Bool} (ready : Band input y columns digits quotient enable) :
    ∃ output actions, Runs scanRight input (output,true) actions ∧
      output.pos = ((columns.length : Int),y) ∧ output.ink = input.ink := by
  obtain ⟨out,acts,ran,_,pos,ink⟩ :=
    ready.scanRight_confined_runs (fun _ => True) (fun _ _ _ => trivial)
  exact ⟨out,acts,ran,pos,ink⟩

/-- The addressed columns of a loaded division. Negative columns are only
observed at or below the initial quotient row. -/
def DivisionRegion (left right : Nat) (top : Int) (site : Site) : Prop :=
  -(left : Int)-3 ≤ site.1 ∧ site.1 ≤ (right : Int) ∧ (0 ≤ site.1 ∨ site.2 ≤ top+1)

/-- Bring-down consumes the first unread digit, shifts the remainder, and opens
one quotient place. The next band is ready for a subtraction trial. -/
theorem bringDown_confined_runs (input : Board limits) (y : Int) (columns : Columns)
    (digit : Digit) (remaining quotient : List Digit) (widthPositive : 0 < columns.length)
    (ready : Band input y columns (digit :: remaining) quotient false)
    (left : Nat) (fits : remaining.length+quotient.length+1 ≤ left) :
    ∃ output actions, Runs bringDown input (output,true) actions ∧
      confines (DivisionRegion left columns.length y) input.pos actions ∧
      Band output (y-7) (bringColumns digit columns) remaining (0 :: quotient) true ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  cases columns with
  | nil => simp at widthPositive
  | cons head tail =>
    let columns := head :: tail
    let region := DivisionRegion left columns.length y
    let shifted := bringColumns digit columns
    let higher := bringColumns head.1 tail
    have sameWidth : shifted.length = columns.length := bringColumns_length _ _
    obtain ⟨atRight, scanActions, scanned, scanSafe, rightPos, rightInk⟩ :=
      ready.scanRight_confined_runs region (fun u lo hi => by simp [region,DivisionRegion,columns,lo] at hi ⊢ <;> omega)
    obtain ⟨beforeCopy, downActions, moved, movedSafe, copyInk, atCopy⟩ := walkBy_confined_runs region south 4 atRight
    have ink := copyInk.trans rightInk
    have copyPos : beforeCopy.pos = ((((digit,head.2) :: higher).length : Int),y-4) := by
      change beforeCopy.pos = ((((digit,head.2) :: higher).length : Int), y-4)
      have same : ((digit,head.2) :: higher) = shifted := rfl
      rw [same, sameWidth]
      simp [atCopy, rightPos, shift, columns, Int.sub_eq_add_neg]
    have beforeInk (u v : Int) : InkDecimal.read beforeCopy u v = InkDecimal.read input u v := by
      simp [InkDecimal.read, ink]
    have yRem : y-4+4 = y := by omega
    have yDiv : y-4+2 = y-2 := by omega
    have fresh (u v : Int) (below : v ≤ y-3) : InkDecimal.read beforeCopy u v = none := by
      rw [beforeInk]
      exact ready.blank_below _ _ below
    have nextDigit : InkDecimal.read beforeCopy (-2) (y-4+4) = some (digitGlyph digit) := by
      rw [beforeInk, yRem]
      exact ready.unreadTrack 0
    have leftOfDivisor : InkDecimal.read beforeCopy (-1) (y-4+2) = none := by
      rw [beforeInk, yDiv]
      exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
    have remDigits (i : Nat) (inside : i < higher.length) :
        InkDecimal.read beforeCopy i (y-4+4) = higher[i]?.map (digitGlyph ∘ Prod.fst) := by
      rw [beforeInk, yRem, ready.remainder i, ← Option.map_map]
      have shiftedValue := bringColumns_left digit columns i (by
        have nextWidth := bringColumns_length head.1 tail
        change higher.length = tail.length at nextWidth
        simp [columns]
        omega)
      rw [← shiftedValue, Option.map_map]
      exact congrArg (fun row => row[i+1]?.map (digitGlyph ∘ Prod.fst))
        (show shifted = (digit,head.2) :: higher from rfl)
    have divDigits (i : Nat) : InkDecimal.read beforeCopy i (y-4+2) =
        ((digit,head.2) :: higher)[i]?.map (digitGlyph ∘ Prod.snd) := by
      rw [beforeInk, yDiv, ready.divisor i, ← Option.map_map,
        ← bringColumns_right digit columns i, Option.map_map]
      exact congrArg (fun row => row[i]?.map (digitGlyph ∘ Prod.snd))
        (show shifted = (digit,head.2) :: higher from rfl)
    obtain ⟨afterRight, rightActions, rightRan, rightSafe, afterRightPos, written, rightFrame⟩ :=
      bringRight_confined_runs beforeCopy (y-4) digit head.2 higher copyPos nextDigit leftOfDivisor
        remDigits divDigits (fun i _ => fresh _ _ (by omega)) (fun i _ => fresh _ _ (by omega))
        region
        (fun u lo hi => by simp [region,DivisionRegion,columns]; have h : higher.length = tail.length := bringColumns_length head.1 tail; omega)
        (fun u lo hi => by simp [region,DivisionRegion,columns]; have h : higher.length = tail.length := bringColumns_length head.1 tail; omega)
        (fun u lo hi => by simp [region,DivisionRegion,columns]; have h : higher.length = tail.length := bringColumns_length head.1 tail; omega)
    have rightReady : RightBand afterRight (y-7) shifted := by
      apply rightBand_from_copy beforeCopy afterRight y shifted fresh
      · intro i inside
        have bound : i ≤ higher.length := by
          change i < ((digit,head.2) :: higher).length at inside
          simp at inside
          omega
        rw [show shifted = (digit,head.2) :: higher from rfl]
        simpa [show y-4-3 = y-7 by omega, show y-4-5 = y-9 by omega] using written i bound
      · intro u v outside
        apply rightFrame
        change ((v ≠ y-7 ∧ v ≠ y-9) ∨ u < 0 ∨ (((digit,head.2) :: higher).length : Int) ≤ u) at outside
        simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int] at outside
        omega
    have preserved (u v : Int) (above : y-3 < v) :
        InkDecimal.read afterRight u v = InkDecimal.read input u v :=
      (rightFrame _ _ (.inl (by omega))).trans (beforeInk _ _)
    have unreadReady (i : Nat) :
        InkDecimal.read afterRight (-2-(i : Int)+(offset (-1) 3).val.1) y =
          remaining[i]?.map digitGlyph := by
      rw [preserved _ _ (by omega)]
      have place : -2-(i : Int)+(offset (-1) 3).val.1 = -2-((i+1 : Nat) : Int) := by
        change -2-(i : Int)+(-1) = _
        omega
      rw [place]
      exact ready.unreadTrack (i+1)
    have oldTrack : LeftTrack afterRight (y+1) quotient := by
      intro i
      rw [preserved _ _ (by omega)]
      exact ready.quotientTrack i
    have oldBoundary : InkDecimal.read afterRight (-1) (y+1) = none := by
      rw [preserved _ _ (by omega)]
      exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
    obtain ⟨output, finishActions, finishRan, finishSafe, finalBand, finishFrame, finishMargin⟩ :=
      finishTracks_confined_runs (offset (-1) 3) (by decide) rfl bringQuotient true afterRight y
        shifted remaining quotient (0::quotient) afterRightPos rightReady unreadReady oldTrack oldBoundary region
        (fun i hi => by simp [region,DivisionRegion]; omega)
        (fun u lo hi => by simp [region,DivisionRegion]; omega)
        (fun _ => by simp [region,DivisionRegion]; omega)
        (fun board p old endBlank blank => by
          obtain ⟨out, acts, ran, confined, pos, track, frame⟩ :=
            bringQuotient_confined_runs board (y-3) quotient p
              (by simpa [show y-3+4=y+1 by omega] using old)
              (by simpa [show y-3+4=y+1 by omega] using endBlank)
              (by simpa [show y-3-3=y-6 by omega] using blank) region
              (fun u lo hi => by simp [region,DivisionRegion]; omega)
              (fun u lo hi => by simp [region,DivisionRegion]; omega)
          refine ⟨out, acts, ran, confined, pos, ?_, ?_⟩
          · simpa [show y-3-3=y-6 by omega] using track
          · intro u v outside
            rw [frame _ _ (by omega)])
    obtain ⟨finalRan,finalSafe⟩ := confinedThen rightRan finishRan rightSafe finishSafe
    obtain ⟨afterScanRan,afterScanSafe⟩ := confinedThen moved finalRan movedSafe finalSafe
    obtain ⟨ran,confined⟩ := confinedThen scanned afterScanRan scanSafe afterScanSafe
    refine ⟨output, scanActions++(downActions++(rightActions++finishActions)), ran, confined, finalBand, fun u v above => (finishFrame u v above).trans (preserved u v above), ?_⟩
    intro v glyph high stored
    have found := finishMargin v glyph high stored
    rw [rightFrame _ _ (.inr (.inl (by decide))), beforeInk] at found
    exact found


theorem bringDown_frame_runs (input : Board limits) (y : Int) (columns : Columns)
    (digit : Digit) (remaining quotient : List Digit) (widthPositive : 0 < columns.length)
    (ready : Band input y columns (digit :: remaining) quotient false) :
    ∃ output actions, Runs bringDown input (output,true) actions ∧
      Band output (y-7) (bringColumns digit columns) remaining (0 :: quotient) true ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  obtain ⟨output,actions,ran,_,band,frame,margin⟩ :=
    bringDown_confined_runs input y columns digit remaining quotient widthPositive ready _ (Nat.le_refl _)
  exact ⟨output,actions,ran,band,frame,margin⟩

theorem bringDown_runs (input : Board limits) (y : Int) (columns : Columns)
    (digit : Digit) (remaining quotient : List Digit) (widthPositive : 0 < columns.length)
    (ready : Band input y columns (digit :: remaining) quotient false) :
    ∃ output actions, Runs bringDown input (output,true) actions ∧
      Band output (y-7) (bringColumns digit columns) remaining (0 :: quotient) true := by
  obtain ⟨output, actions, ran, final, _, _⟩ :=
    bringDown_frame_runs input y columns digit remaining quotient widthPositive ready
  exact ⟨output, actions, ran, final⟩

def trialRow (success : Bool) : Int := if success then -1 else 0
def trialDigit (success : Bool) (digit : Digit) : Digit :=
  if success then increment digit else digit

private theorem routeTrial_confined_runs (success : Bool) (input : Board limits) (y : Int)
    (columns : Columns) (remaining higher : List Digit) (digit : Digit)
    (cursor : input.pos = ((columns.length : Int),y))
    (remTrack : ∀ i : Nat, i < columns.length →
      InkDecimal.read input i (y + trialRow success) = columns[i]?.map (digitGlyph ∘ Prod.fst))
    (divTrack : ∀ i : Nat, InkDecimal.read input i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (leftOfDivisor : InkDecimal.read input (-1) (y-2) = none)
    (unreadTrack : LeftTrack input y remaining)
    (quotientTrack : LeftTrack input (y+1) (digit :: higher))
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (fresh : ∀ u v, v ≤ y-3 → InkDecimal.read input u v = none)
    (left : Nat) (fits : remaining.length+higher.length+1 ≤ left) :
    ∃ output actions, Runs (routeTrial success) input (output,true) actions ∧
      confines (DivisionRegion left columns.length y) input.pos actions ∧
      Band output (y-7) columns remaining (trialDigit success digit :: higher) success ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  let region := DivisionRegion left columns.length y
  obtain ⟨beforeCopy, downActions, moved, movedSafe, ink, atCopy⟩ :=
    walkBy_confined_runs region south 4 input
  have copyPos : beforeCopy.pos = ((columns.length : Int),y-4) := by
    simp [atCopy, cursor, shift, Int.sub_eq_add_neg]
  have beforeInk (u v : Int) : InkDecimal.read beforeCopy u v = InkDecimal.read input u v := by
    simp [InkDecimal.read, ink]
  have guide (i : Nat) (within : i ≤ columns.length) :
      (InkDecimal.read beforeCopy (0+(i : Int)+(offset (-1) 2).val.1)
        (y-4+(offset (-1) 2).val.2)).isSome = decide (0 < i) := by
    rw [beforeInk]
    cases i with
    | zero => simpa [show y-4+2=y-2 by omega] using leftOfDivisor
    | succ i =>
      have index : 0+((i+1 : Nat) : Int)+(offset (-1) 2).val.1 = i := by
        change 0 + ((i+1 : Nat) : Int) + (-1) = _
        omega
      rw [index]
      simp [show y-4+2=y-2 by omega, divTrack i, List.getElem?_eq_getElem (show i<columns.length by omega)]
  let source : Offset limits := if success then offset 0 3 else offset 0 4
  have sourceX : source.val.1 = 0 := by cases success <;> rfl
  have sourceY : y-4+source.val.2 = y+trialRow success := by
    cases success <;> simp [source, trialRow] <;> omega
  have separate : offset 0 (-3) ≠ source := by cases success <;> decide
  have offRem : source.val.2 ≠ -3 := by cases success <;> decide
  have offDiv : source.val.2 ≠ -5 := by cases success <;> decide
  obtain ⟨afterRight, rightActions, rightRan, rightSafe, afterPos, written, rightFrame⟩ :=
    copyRight_confined_runs source separate (offset (-1) 2) offRem offDiv (by decide) (by decide)
      beforeCopy 0 (y-4) columns (by simpa using copyPos) guide
      (fun i inside => by simpa [beforeInk, sourceX, sourceY] using remTrack i inside)
      (fun i _ => by simpa [beforeInk, show y-4+2=y-2 by omega] using divTrack i)
      (fun _ _ => by rw [beforeInk]; exact fresh _ _ (by omega))
      (fun _ _ => by rw [beforeInk]; exact fresh _ _ (by omega))
      region
      (fun i hi => by simp [region,DivisionRegion]; omega)
      (fun i hi => by simp [sourceX,region,DivisionRegion]; omega)
  have rightReady : RightBand afterRight (y-7) columns := by
    apply rightBand_from_copy beforeCopy afterRight y columns (fun u v below => by rw [beforeInk]; exact fresh _ _ below)
    · intro i inside
      simpa [show y-4-3=y-7 by omega, show y-4-5=y-9 by omega] using written i inside
    · intro u v outside
      apply rightFrame
      omega
  have preserved (u v : Int) (above : y-3 < v) :
      InkDecimal.read afterRight u v = InkDecimal.read input u v :=
    (rightFrame _ _ (.inl (by omega))).trans (beforeInk _ _)
  let transform : Digit → Digit := if success then increment else id
  obtain ⟨output, finalActions, finalRan, finalSafe, finalBand, finishFrame, finishMargin⟩ :=
    finishTracks_confined_runs (offset 0 3) (by decide) rfl (copyQuotient transform) success afterRight y
      columns remaining (digit :: higher) (trialDigit success digit :: higher) afterPos rightReady
      (fun i => by rw [preserved _ _ (by omega)]; simpa using unreadTrack i)
      (fun i => by rw [preserved _ _ (by omega)]; exact quotientTrack i)
      (by rw [preserved _ _ (by omega)]; exact quotientBoundary) region
      (fun i hi => by simp [region,DivisionRegion]; omega)
      (fun u lo hi => by simp [region,DivisionRegion]; omega)
      (fun _ => by simp [region,DivisionRegion]; omega)
      (fun board p old atMargin blank => by
        obtain ⟨out, acts, ran, observed, pos, track, frame⟩ := copyQuotient_confined_runs transform board (y-3) digit higher p
          (by simpa [show y-3+4=y+1 by omega] using old)
          (by simpa [show y-3+4=y+1 by omega] using atMargin)
          (by simpa [show y-3-3=y-6 by omega] using blank) region
          (fun u lo hi => by simp [region,DivisionRegion]; omega)
          (fun u lo hi => by simp [region,DivisionRegion]; omega)
        refine ⟨out, acts, ran, observed, pos, ?_, ?_⟩
        · cases success <;> simpa [show y-3-3=y-6 by omega, transform, trialDigit] using track
        · intro u v outside
          rw [frame _ _ (by omega)])
  obtain ⟨joined,safe⟩ := confinedThen rightRan finalRan rightSafe finalSafe
  obtain ⟨ran,confined⟩ := confinedThen moved joined movedSafe safe
  refine ⟨output, downActions++(rightActions++finalActions), ?_, confined, finalBand, fun u v above => (finishFrame u v above).trans (preserved u v above), ?_⟩
  · cases success <;> exact ran
  · intro v glyph high stored
    have found := finishMargin v glyph high stored
    rw [rightFrame _ _ (.inr (.inl (by decide))), beforeInk] at found
    exact found


private theorem routeTrial_runs (success : Bool) (input : Board limits) (y : Int)
    (columns : Columns) (remaining higher : List Digit) (digit : Digit)
    (cursor : input.pos = ((columns.length : Int),y))
    (remTrack : ∀ i : Nat, i < columns.length →
      InkDecimal.read input i (y + trialRow success) = columns[i]?.map (digitGlyph ∘ Prod.fst))
    (divTrack : ∀ i : Nat, InkDecimal.read input i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (leftOfDivisor : InkDecimal.read input (-1) (y-2) = none)
    (unreadTrack : LeftTrack input y remaining)
    (quotientTrack : LeftTrack input (y+1) (digit :: higher))
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (fresh : ∀ u v, v ≤ y-3 → InkDecimal.read input u v = none) :
    ∃ output actions, Runs (routeTrial success) input (output,true) actions ∧
      Band output (y-7) columns remaining (trialDigit success digit :: higher) success ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  obtain ⟨out,actions,ran,_,band,frame,margin⟩ :=
    routeTrial_confined_runs success input y columns remaining higher digit cursor remTrack divTrack
      leftOfDivisor unreadTrack quotientTrack quotientBoundary fresh _ (Nat.le_refl _)
  exact ⟨out,actions,ran,band,frame,margin⟩

private theorem sweepOnce_runs (sensor : Sensor limits) (body : Code limits)
    (input output : Board limits) (actions : List (Action limits))
    (entered : sees input sensor = true) (ran : Runs body input (output,true) actions)
    (halt : sees output sensor = false) :
    ∃ trace, Runs (.sweep sensor body .stop) input (output,true) trace := by
  let invariant (i : Nat) (board : Board limits) :=
    if i = 0 then board = input else board = output
  have step (i : Nat) (before : i < 1) (board : Board limits) (ready : invariant i board) :
      sees board sensor = true ∧
        ∃ next trail, Runs body board (next,true) trail ∧ invariant (i+1) next := by
    have index : i = 0 := by omega
    have here : board = input := by simpa [invariant, index] using ready
    subst board
    exact ⟨entered, output, actions, ran, by simp [invariant, index]⟩
  have stop (board : Board limits) (ready : invariant 1 board) : sees board sensor = false := by
    have here : board = output := by simpa [invariant] using ready
    exact here ▸ halt
  obtain ⟨next, trace, finished, equal⟩ :=
    sweep_runs sensor body invariant 1 step stop input (by simp [invariant])
  have result : next = output := by simpa [invariant] using equal
  exact ⟨trace, result ▸ finished⟩

private theorem sweepZero_runs (sensor : Sensor limits) (body : Code limits)
    (input : Board limits) (unset : sees input sensor = false) :
    ∃ actions, Runs (.sweep sensor body .stop) input (input,true) actions := by
  have ran : eval 2 (.sweep sensor body .stop) input = some ((input,true),[test sensor body]) := by
    simp [eval, unset, bind, Option.bind, pure]
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  exact ⟨actions, ⟨2, _, labelled⟩⟩

private theorem route_after_carry_confined (input output : Board limits) (y : Int) (columns : Columns)
    (remaining quotient : List Digit) (carry : Carry) (actions : List (Action limits))
    (carryRead : sample input (offset 0 2) = some (carryGlyph carry))
    (routed : Runs (routeTrial (carry == 1)) input (output,true) actions)
    (ready : Band output y columns remaining quotient (carry == 1))
    (region : Site → Prop) (confined : confines region input.pos actions)
    (atInput : region (shift input.pos (0,2))) (atOut : region (shift output.pos (0,2))) :
    ∃ allActions, Runs afterSubtraction input (output,true) allActions ∧ confines region input.pos allActions := by
  let failure : Sensor limits := .isGlyph (offset 0 2) (carryGlyph 0)
  let success : Sensor limits := .isGlyph (offset 0 2) (carryGlyph 1)
  have clear : sample output (offset 0 2) = none := by
    change InkDecimal.read output _ _ = _
    rw [ready.cursor]
    exact ready.blank _ _ (by change y+2 ≤ y+4; omega) (by change ¬ BandSlots y columns.length 0 (y+2); unfold BandSlots; omega)
  have noFailure : sees output failure = false := by simp [failure, sees, clear]
  have noSuccess : sees output success = false := by simp [success, sees, clear]
  have casesCarry : carry = 0 ∨ carry = 1 := by
    have values : carry.val = 0 ∨ carry.val = 1 := by omega
    exact values.imp Fin.ext Fin.ext
  rcases casesCarry with zero | one
  · subst carry
    have isFailure : sees input failure = true := by simp [failure,sees,carryRead,glyph]
    obtain ⟨stop,stopped,stopSafe⟩ := confinedStop region failure (routeTrial false) output noFailure atOut
    obtain ⟨a,first,firstSafe⟩ :=
      confinedStep region failure (routeTrial false) isFailure atInput routed stopped confined stopSafe
    obtain ⟨b,last,lastSafe⟩ := confinedStop region success (routeTrial true) output noSuccess atOut
    obtain ⟨ran,safe⟩ := confinedThen first last firstSafe lastSafe
    exact ⟨a++b,ran,safe⟩
  · subst carry
    have isSuccess : sees input success = true := by simp [success,sees,carryRead]
    have notFailure : sees input failure = false := by simp [failure,sees,carryRead,glyph]
    obtain ⟨a,first,firstSafe⟩ := confinedStop region failure (routeTrial false) input notFailure atInput
    obtain ⟨stop,stopped,stopSafe⟩ := confinedStop region success (routeTrial true) output noSuccess atOut
    obtain ⟨b,last,lastSafe⟩ :=
      confinedStep region success (routeTrial true) isSuccess atInput routed stopped confined stopSafe
    obtain ⟨ran,safe⟩ := confinedThen first last firstSafe lastSafe
    exact ⟨a++b,ran,safe⟩

private theorem route_after_carry (input output : Board limits) (y : Int) (columns : Columns)
    (remaining quotient : List Digit) (carry : Carry) (actions : List (Action limits))
    (carryRead : sample input (offset 0 2) = some (carryGlyph carry))
    (routed : Runs (routeTrial (carry == 1)) input (output,true) actions)
    (ready : Band output y columns remaining quotient (carry == 1)) :
    ∃ allActions, Runs afterSubtraction input (output,true) allActions := by
  obtain ⟨actions,ran,_⟩ := route_after_carry_confined input output y columns remaining quotient carry
    actions carryRead routed ready (fun _ => True) (confines_all _ _) trivial trivial
  exact ⟨actions,ran⟩

/-- Route the selected remainder after the subtraction, updating the quotient digit
and enabling another trial exactly when the terminal carry is one. -/
theorem afterSubtraction_confined_runs (input : Board limits) (y : Int)
    (columns : Columns) (remaining higher : List Digit) (digit : Digit) (carry : Carry)
    (cursor : input.pos = ((columns.length : Int),y))
    (carryRead : sample input (offset 0 2) = some (carryGlyph carry))
    (remTrack : ∀ i : Nat, i < columns.length →
      InkDecimal.read input i (y + trialRow (carry == 1)) = columns[i]?.map (digitGlyph ∘ Prod.fst))
    (divTrack : ∀ i : Nat, InkDecimal.read input i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (leftOfDivisor : InkDecimal.read input (-1) (y-2) = none)
    (unreadTrack : LeftTrack input y remaining)
    (quotientTrack : LeftTrack input (y+1) (digit :: higher))
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (fresh : ∀ u v, v ≤ y-3 → InkDecimal.read input u v = none)
    (left : Nat) (fits : remaining.length+higher.length+1 ≤ left) :
    ∃ output actions, Runs afterSubtraction input (output,true) actions ∧
      confines (DivisionRegion left columns.length y) input.pos actions ∧
      Band output (y-7) columns remaining (trialDigit (carry == 1) digit :: higher) (carry == 1) ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  obtain ⟨output, routedActions, routed, confined, ready, frame, margin⟩ :=
    routeTrial_confined_runs (carry == 1) input y columns remaining higher digit cursor remTrack
      divTrack leftOfDivisor unreadTrack quotientTrack quotientBoundary fresh left fits
  obtain ⟨actions, ran, safe⟩ := route_after_carry_confined input output (y-7) columns remaining
    (trialDigit (carry == 1) digit :: higher) carry routedActions carryRead routed ready
    (DivisionRegion left columns.length y) confined
    (by rw [cursor]; simp [shift,DivisionRegion]; omega)
    (by rw [ready.cursor]; simp [shift,DivisionRegion]; omega)
  exact ⟨output, actions, ran, safe, ready, frame, margin⟩


theorem afterSubtraction_frame_runs (input : Board limits) (y : Int)
    (columns : Columns) (remaining higher : List Digit) (digit : Digit) (carry : Carry)
    (cursor : input.pos = ((columns.length : Int),y))
    (carryRead : sample input (offset 0 2) = some (carryGlyph carry))
    (remTrack : ∀ i : Nat, i < columns.length →
      InkDecimal.read input i (y + trialRow (carry == 1)) = columns[i]?.map (digitGlyph ∘ Prod.fst))
    (divTrack : ∀ i : Nat, InkDecimal.read input i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (leftOfDivisor : InkDecimal.read input (-1) (y-2) = none)
    (unreadTrack : LeftTrack input y remaining)
    (quotientTrack : LeftTrack input (y+1) (digit :: higher))
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (fresh : ∀ u v, v ≤ y-3 → InkDecimal.read input u v = none) :
    ∃ output actions, Runs afterSubtraction input (output,true) actions ∧
      Band output (y-7) columns remaining (trialDigit (carry == 1) digit :: higher) (carry == 1) ∧
      (∀ u v, y-3 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      HighMargin input output := by
  obtain ⟨out,actions,ran,_,band,frame,margin⟩ :=
    afterSubtraction_confined_runs input y columns remaining higher digit carry cursor carryRead remTrack
      divTrack leftOfDivisor unreadTrack quotientTrack quotientBoundary fresh _ (Nat.le_refl _)
  exact ⟨out,actions,ran,band,frame,margin⟩

theorem afterSubtraction_runs (input : Board limits) (y : Int)
    (columns : Columns) (remaining higher : List Digit) (digit : Digit) (carry : Carry)
    (cursor : input.pos = ((columns.length : Int),y))
    (carryRead : sample input (offset 0 2) = some (carryGlyph carry))
    (remTrack : ∀ i : Nat, i < columns.length →
      InkDecimal.read input i (y + trialRow (carry == 1)) = columns[i]?.map (digitGlyph ∘ Prod.fst))
    (divTrack : ∀ i : Nat, InkDecimal.read input i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd))
    (leftOfDivisor : InkDecimal.read input (-1) (y-2) = none)
    (unreadTrack : LeftTrack input y remaining)
    (quotientTrack : LeftTrack input (y+1) (digit :: higher))
    (quotientBoundary : InkDecimal.read input (-1) (y+1) = none)
    (fresh : ∀ u v, v ≤ y-3 → InkDecimal.read input u v = none) :
    ∃ output actions, Runs afterSubtraction input (output,true) actions ∧
      Band output (y-7) columns remaining (trialDigit (carry == 1) digit :: higher) (carry == 1) := by
  obtain ⟨output, actions, ran, ready, _, _⟩ := afterSubtraction_frame_runs input y columns remaining higher
    digit carry cursor carryRead remTrack divTrack leftOfDivisor unreadTrack quotientTrack quotientBoundary fresh
  exact ⟨output, actions, ran, ready⟩

/-- The standalone display has the same layout as a loaded initial band. -/
theorem display_band (input : DivmodInput) :
    Band (display input) 0 (initialColumns input) (dividendDigits input) [] false := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have nonneg : 0 ≤ (i : Int) := by omega
    have tooEast : ¬ (i : Int) ≤ -2 := by omega
    simp [display, InkDecimal.read, nonneg, tooEast]
  · intro i
    have nonneg : 0 ≤ (i : Int) := by omega
    simp [display, InkDecimal.read, nonneg]
  · intro i
    have onLeft : -2-(i : Int) ≤ -2 := by omega
    have index : (-(-2-(i : Int))-2).toNat = i := by omega
    simp [display, InkDecimal.read, onLeft, index]
  · intro i
    have onLeft : ¬ 0 ≤ -2-(i : Int) := by omega
    simp [display, InkDecimal.read]
  · rfl
  · intro u v _ outside
    simp only [BandSlots] at outside
    change (if u ≤ -2 ∧ v = 0 then (dividendDigits input)[(-u-2).toNat]?.map digitGlyph
      else if 0 ≤ u then
        if v = 0 then (initialColumns input)[u.toNat]?.map (digitGlyph ∘ Prod.fst)
        else if v = -2 then (initialColumns input)[u.toNat]?.map (digitGlyph ∘ Prod.snd)
        else none
      else none) = none
    have notLeft : ¬ (u ≤ -2 ∧ v = 0) := by omega
    rw [ite_eq_right notLeft]
    by_cases nonnegative : 0 ≤ u
    · rw [ite_eq_left nonnegative]
      by_cases inWidth : u < ((initialColumns input).length : Int)
      · have notRem : v ≠ 0 := by omega
        have notDiv : v ≠ -2 := by omega
        simp [notRem, notDiv]
      · have getNone : (initialColumns input)[u.toNat]? = none := List.getElem?_eq_none (by omega)
        simp [getNone]
    · exact ite_eq_right nonnegative



private theorem readRow_loaded (exactWidth : Bool) (board : Board limits) (x y direction : Int)
    (digits : List Digit) (fuel : Nat) (fits : digits.length ≤ fuel)
    (exactFits : exactWidth = true → digits.length = fuel)
    (row : ∀ i : Nat, InkDecimal.read board (x+(i : Int)*direction) y = digits[i]?.map digitGlyph) :
    readRow exactWidth board x y direction fuel = some (InkBand.digitValue digits) := by
  induction digits generalizing x fuel with
  | nil =>
    have none : InkDecimal.read board x y = none := by simpa using row 0
    cases fuel with
    | zero => simp [readRow, none, InkBand.digitValue]
    | succ fuel =>
      cases exactWidth <;> simp_all [readRow, InkBand.digitValue]
  | cons digit rest ih =>
    have first : InkDecimal.read board x y = some (digitGlyph digit) := by simpa using row 0
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      have tail : ∀ i : Nat, InkDecimal.read board (x+direction+(i : Int)*direction) y =
          rest[i]?.map digitGlyph := by
        intro i
        have address : x+direction+(i : Int)*direction = x+((i+1 : Nat) : Int)*direction := by
          simp [Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]
        rw [address]
        exact row (i+1)
      have ran := ih (x+direction) fuel (by simpa using fits)
        (fun h => by simpa using exactFits h) tail
      simp [readRow, first, ran, digit.isLt, glyph, InkBand.digitValue]

private theorem inputValue_digits (get : Digit × Digit → Digit) (cols : Columns) :
    InkBand.digitValue (cols.map get) = inputValue get cols := by
  induction cols with
  | nil => rfl
  | cons head rest ih => simp [InkBand.digitValue, inputValue, ih]

/-- Read both physically written answer rows at the final cursor width. -/
theorem band_readout (band output : Board limits) (y : Int) (columns : Columns)
    (quotient : List Digit) (ready : Band band y columns [] quotient false)
    (pos : output.pos = ((columns.length : Int),y)) (ink : output.ink = band.ink)
    (below : y < 0) (quotientNonempty : 0 < quotient.length) (fits : quotient.length ≤ columns.length) :
    readout output = some (InkBand.digitValue quotient,inputValue Prod.fst columns) := by
  have qrow (i : Nat) : InkDecimal.read output (-2+(i : Int)*(-1)) (y+1) =
      quotient[i]?.map digitGlyph := by
    simpa [InkDecimal.read, ink, Int.sub_eq_add_neg] using ready.quotientTrack i
  have rrow (i : Nat) : InkDecimal.read output (0+(i : Int)*1) y =
      (columns.map Prod.fst)[i]?.map digitGlyph := by
    simpa [InkDecimal.read, ink, List.getElem?_map, Option.map_map] using ready.remainder i
  have qfirst : (InkDecimal.read output (-2) (y+1)).isSome = true := by
    have cell := qrow 0
    simpa [List.getElem?_eq_getElem quotientNonempty] using congrArg Option.isSome cell
  have positive : 0 < columns.length := by omega
  have rfirst : (InkDecimal.read output 0 y).isSome = true := by
    have cell := rrow 0
    have inside : 0 < (columns.map Prod.fst).length := by simpa using positive
    simpa [List.getElem?_eq_getElem inside] using congrArg Option.isSome cell
  have quotientRead := readRow_loaded false output (-2) (y+1) (-1) quotient columns.length fits (by simp) qrow
  have remainderRead := readRow_loaded true output 0 y 1 (columns.map Prod.fst) columns.length
    (by simp) (by simp) rrow
  simp [readout, pos, below, positive, qfirst, rfirst, quotientRead, remainderRead,
    inputValue_digits, guard, bind, Option.bind, pure]

/-- Read the full denominator and check the output bounds of a mixed number. -/
theorem band_readoutMixed (band output : Board limits) (y : Int) (columns : Columns)
    (quotient : List Digit) (ready : Band band y columns [] quotient false)
    (pos : output.pos = ((columns.length : Int),y)) (ink : output.ink = band.ink)
    (below : y < 0) (quotientNonempty : 0 < quotient.length) (fits : quotient.length ≤ columns.length)
    (whole : 0 < InkBand.digitValue quotient) (den : 2 ≤ inputValue Prod.snd columns)
    (rem : inputValue Prod.fst columns < inputValue Prod.snd columns) :
    readoutMixed output = some ⟨_, _, _, whole, den, rem⟩ := by
  have drow (i : Nat) : InkDecimal.read output (0+(i : Int)*1) (y-2) =
      (columns.map Prod.snd)[i]?.map digitGlyph := by
    simpa [InkDecimal.read, ink, List.getElem?_map, Option.map_map] using ready.divisor i
  have denominatorRead := readRow_loaded true output 0 (y-2) 1 (columns.map Prod.snd)
    columns.length (by simp) (by simp) drow
  have pair := band_readout band output y columns quotient ready pos ink below quotientNonempty fits
  simp [readoutMixed, pair, pos, denominatorRead, inputValue_digits, whole, den, rem,
    bind, Option.bind]

end Grade4.InkDivide
