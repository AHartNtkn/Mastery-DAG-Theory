import InkReductionMotion

/-! Cursor and frame facts for the written-GCD ferry. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs)
open InkGcd (scan)


/-- A worksheet in which the GCD is on the left and the right-hand track leads to the guide. -/
structure FerrySource (board : Board limits) (bottom : Int) (digits : List Digit) : Prop where
  source : InkDivide.LeftTrack board bottom digits
  gap : board.ink (-1,bottom) = none
  right : ∀ x, 0 ≤ x → x ≤ (digits.length : Int) →
    (board.ink (x,bottom)).isSome = decide (x < (digits.length : Int))

private theorem FerrySource.congr {board out : Board limits} {bottom : Int} {digits : List Digit}
    (ready : FerrySource board bottom digits) (same : ∀ u, out.ink (u,bottom) = board.ink (u,bottom)) :
    FerrySource out bottom digits :=
  ⟨fun i => (same _).trans (ready.source i), (same _).trans ready.gap,
   fun x lo hi => by rw [same]; exact ready.right x lo hi⟩

/-- A prefix of source cells has already been marked as copied. -/
def CopiedPrefix (board : Board limits) (bottom : Int) (count : Nat) : Prop :=
  ∀ u, u ≤ -2 → (board.ink (u,bottom-1)).isSome = decide (-2-(count : Int) < u)

/-- Walk from the foot of the guide to the first source digit still unmarked. -/
theorem toDividend_runs (input : Board limits) (bottom : Int) (digits : List Digit)
    (count : Nat) (nonempty : 0 < digits.length)
    (source : FerrySource input bottom digits) (marks : CopiedPrefix input bottom count)
    (cursor : input.pos = ((digits.length : Int)+3,bottom)) :
    ∃ output actions, Runs toDividend input (output,true) actions ∧
      output.pos = (-2-(count : Int),bottom) ∧ output.ink = input.ink := by
  let edge := (digits.length : Int)-1
  obtain ⟨inside,a,moved,ink,position⟩ := walkBy_runs west 4 input
  have atEdge : inside.pos = (edge,bottom) := by simp [position,cursor,shift,edge] <;> omega
  obtain ⟨left,b,back,pos,backInk⟩ :=
    scanWest_runs inside edge bottom 0 (offset (-1) 0) atEdge (by dsimp [edge]; omega)
      (fun u lo hi => by
        change (inside.ink (u+(-1),bottom+0)).isSome = decide (0 < u)
        rw [ink,Int.add_zero]
        by_cases zero : u = 0
        · subst u
          simp [source.gap]
        · have slot := source.right (u+(-1)) (by omega) (by dsimp [edge] at hi; omega)
          rw [slot]
          simp [show u+(-1) < (digits.length : Int) by dsimp [edge] at hi; omega, show 0 < u by omega])
  obtain ⟨lead,c,crossed,leadInk,leadPos⟩ := walkBy_runs west 2 left
  have atLead : lead.pos = (-2,bottom) := by simp [leadPos,pos,shift]
  have allInk := leadInk.trans (backInk.trans ink)
  obtain ⟨out,d,rest,outPos,outInk⟩ :=
    scanWest_runs lead (-2) bottom (-2-(count : Int)) (offset 0 (-1)) atLead (by omega)
      (fun u lo hi => by
        change (lead.ink (u+0,bottom+(-1))).isSome = _
        rw [allInk,Int.add_zero]
        exact marks u hi)
  obtain ⟨actions,ran⟩ := runs_then ⟨a,moved⟩ (runs_then ⟨b,back⟩ (runs_then ⟨c,crossed⟩ ⟨d,rest⟩))
  exact ⟨out,actions,ran,outPos,outInk.trans allInk⟩

/-- From a digit on the left answer, cross to the foot of its side guide. -/
theorem toGuide_runs (input : Board limits) (bottom : Int) (digits : List Digit) (i : Nat)
    (inside : i < digits.length)
    (source : FerrySource input bottom digits)
    (cursor : input.pos = (-2-(i : Int),bottom)) :
    ∃ output actions,
      Runs (InkGcd.seq [scan (offset 1 0) east, walkBy east 2, scan (offset 0 0) east,
        walkBy east 3]) input (output,true) actions ∧
      output.pos = ((digits.length : Int)+3,bottom) ∧ output.ink = input.ink := by
  obtain ⟨lead,a,swept,leadPos,leadInk⟩ :=
    scanEast_runs input (-2-(i : Int)) bottom (-2) (offset 1 0) cursor (by omega)
      (fun u lo hi => by
        change (input.ink (u+1,bottom+0)).isSome = _
        rw [Int.add_zero]
        by_cases last : u = -2
        · subst u
          simpa using congrArg Option.isSome source.gap
        · let j := (-3-u).toNat
          have addr : u+1 = -2-(j : Int) := by dsimp [j]; omega
          have index : j < digits.length := by dsimp [j]; omega
          rw [addr, show input.ink (-2-(j : Int),bottom) = _ from source.source j,
            List.getElem?_eq_getElem index]
          simp [show u < -2 by omega])
  obtain ⟨head,b,crossed,headInk,headPos⟩ := walkBy_runs east 2 lead
  have atHead : head.pos = (0,bottom) := by simp [headPos,leadPos,shift]
  have startInk := headInk.trans leadInk
  obtain ⟨edge,c,widthScanned,edgePos,edgeInk⟩ :=
    scanEast_runs head 0 bottom (digits.length : Int) (offset 0 0) atHead (by omega)
      (fun u lo hi => by
        simpa [startInk] using source.right u lo hi)
  obtain ⟨out,d,walked,ink,position⟩ := walkBy_runs east 3 edge
  obtain ⟨actions,ran⟩ := runs_then ⟨a,swept⟩ (runs_then ⟨b,crossed⟩
    (runs_then ⟨c,widthScanned⟩ ⟨d,walked⟩))
  exact ⟨out,actions,ran,by simp [position,edgePos,shift],ink.trans (edgeInk.trans startInk)⟩

/-- At the upper landing, one copied digit extends the destination to the west. -/
theorem placeFerryDigit_runs (input : Board limits) (right top : Int) (count : Nat) (digit : Digit)
    (cursor : input.pos = (right+2,top))
    (old : ∀ u, right-(count : Int) ≤ u → u ≤ right+1 →
      (input.ink (u,top)).isSome = decide (right-(count : Int) < u ∧ u ≤ right)) :
    ∃ out actions, Runs (InkGcd.seq [walkBy west 2, scan (offset 0 0) west,
        stampAt (offset 0 0) digit, scan (offset 1 0) east, walkBy east 2])
      input (out,true) actions ∧ out.pos = (right+2,top) ∧
      ∀ u v, out.ink (u,v) =
        if (u,v) = (right-(count : Int),top) then some (digitGlyph digit) else input.ink (u,v) := by
  let left := right-(count : Int)
  obtain ⟨near,a,walked,nearInk,nearPos⟩ := walkBy_runs west 2 input
  have atRight : near.pos = (right,top) := by simp [nearPos,cursor,shift] <;> omega
  obtain ⟨cell,b,swept,cellPos,cellInk⟩ :=
    scanWest_runs near right top left (offset 0 0) atRight (by dsimp [left]; omega)
      (fun u lo hi => by
        change (near.ink (u+0,top+0)).isSome = _
        rw [nearInk,Int.add_zero,Int.add_zero,old u lo (by omega)]
        by_cases h : left < u
        · simp [h, left, hi]
        · simp [h, left])
  have stable := cellInk.trans nearInk
  have blank : sample cell (offset 0 0) = none := by
    have mark : (input.ink (left,top)).isSome = false := by
      rw [old left (Int.le_refl _) (by dsimp [left]; omega)]
      simp [left]
    simpa [sample,cellPos,shift,stable] using Option.isSome_eq_false_iff.mp mark
  let written := write cell (offset 0 0) (digitGlyph digit)
  have writtenInk (u v : Int) : written.ink (u,v) =
      if (u,v) = (left,top) then some (digitGlyph digit) else input.ink (u,v) := by
    simp [written,write,cellPos,shift,stable]
  obtain ⟨back,c,scanned,backPos,backInk⟩ :=
    scanEast_runs written left top right (offset 1 0)
      (by simpa [written,write] using cellPos) (by dsimp [left]; omega)
      (fun u lo hi => by
        change (written.ink (u+1,top+0)).isSome = _
        rw [Int.add_zero, writtenInk, ite_eq_right (by intro eq; have := congrArg Prod.fst eq; simp at this; omega),
          old (u+1) (by omega) (by omega)]
        by_cases h : u < right
        · simp [h, show right-(count : Int) < u+1 by omega, show u+1 ≤ right by omega]
        · simp [h, show ¬ u+1 ≤ right by omega])
  obtain ⟨out,d,returned,ink,pos⟩ := walkBy_runs east 2 back
  obtain ⟨actions,ran⟩ := runs_then ⟨a,walked⟩ (runs_then ⟨b,swept⟩
    (runs_then (stampAt_runs cell (offset 0 0) digit blank) (runs_then ⟨c,scanned⟩ ⟨d,returned⟩)))
  exact ⟨out,actions,ran,by simp [pos,backPos,shift],fun u v => by rw [ink,backInk,writtenInk]⟩

/-- Physical state after one prefix of the GCD's most-significant digits has
been ferried to the upper answer row. -/
structure FerryState (board : Board limits) (bottom top : Int) (digits : List Digit)
    (count : Nat) : Prop where
  cursor : board.pos = (-2-(count : Int),bottom)
  source : FerrySource board bottom digits
  marks : CopiedPrefix board bottom count
  markGap : board.ink (-1,bottom-1) = none
  guide : ∀ v, bottom-1 ≤ v → v ≤ top →
    (board.ink ((digits.length : Int)+3,v)).isSome = decide (bottom ≤ v ∧ v < top)
  destination : ∀ u, 1 ≤ u → u ≤ (digits.length : Int)+2 →
    board.ink (u,top) =
      if u ≤ (digits.length : Int)+1 then
        (digits.take count)[((digits.length : Int)+1-u).toNat]?.map digitGlyph
      else none

/-- The ferry copies to its destination row and marks progress on its source. -/
def FerryWrites (bottom top : Int) (width : Nat) (u v : Int) : Prop :=
  (v = bottom-1 ∧ -2-(width : Int) < u ∧ u ≤ -2) ∨
    (v = top ∧ 2 ≤ u ∧ u ≤ (width : Int)+1)

/-- One ferry step performs exactly the progress mark and digit write. -/
theorem ferryDigit_runs (input : Board limits) (bottom top : Int) (digits : List Digit)
    (count : Nat) (inside : count < digits.length) (above : bottom < top)
    (ready : FerryState input bottom top digits count) :
    ∃ out actions, Runs (ferryDigit digits[count]) input (out,true) actions ∧
      FerryState out bottom top digits (count+1) ∧
      (∀ u v, ¬ FerryWrites bottom top digits.length u v → out.ink (u,v) = input.ink (u,v)) := by
  let w := (digits.length : Int)
  let src := -2-(count : Int)
  let dst := w+1-(count : Int)
  let digit := digits[count]
  have markBlank : sample input (offset 0 (-1)) = none := by
    have unmarked := ready.marks src (by dsimp [src]; omega)
    have vacant : input.ink (src,bottom-1) = none :=
      by
        have absent : (input.ink (src,bottom-1)).isSome = false := by simpa [src] using unmarked
        cases actual : input.ink (src,bottom-1) <;> simp [actual] at absent ⊢
    simpa [sample, shift, ready.cursor, src, Int.sub_eq_add_neg] using vacant
  let marked := write input (offset 0 (-1)) (digitGlyph 1)
  have markedInk (u v : Int) : marked.ink (u,v) =
      if (u,v) = (src,bottom-1) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked, write, ready.cursor, src, shift, Int.sub_eq_add_neg]
  have markedSource : FerrySource marked bottom digits :=
    ready.source.congr (fun u => by rw [markedInk, ite_eq_right (by intro h; cases Prod.mk.inj h; omega)])
  obtain ⟨rail,a,route,railPos,railInk⟩ := toGuide_runs marked bottom digits count inside
    markedSource ready.cursor
  obtain ⟨high,b,risen,highPos,highInk⟩ := ascendGuide_runs rail (w+3) bottom top (by omega)
    railPos (fun v lo hi => by
      rw [railInk, markedInk, ite_eq_right (by intro h; have := congrArg Prod.fst h; simp at this; dsimp [w,src] at this; omega), ready.guide _ (by omega) hi]
      simp [lo])
  have highStable := highInk.trans railInk
  have oldLength : (digits.take count).length = count := by
    simp [Nat.min_eq_left (Nat.le_of_lt inside)]
  have oldTrack (u : Int) (lo : dst ≤ u) (hi : u ≤ w+2) :
      (high.ink (u,top)).isSome = decide (dst < u ∧ u ≤ w+1) := by
    rw [highStable, markedInk, ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this; omega),
      ready.destination u (by dsimp [dst,w] at lo; omega) hi]
    by_cases atRow : u ≤ w+1
    · rw [ite_eq_left atRow]
      by_cases present : dst < u
      · have bounded : (w+1-u).toNat < (digits.take count).length := by rw [oldLength]; dsimp [dst] at present; omega
        rw [List.getElem?_eq_getElem bounded]
        simp [present, atRow]
      · have beyond : (digits.take count).length ≤ (w+1-u).toNat := by rw [oldLength]; dsimp [dst] at present; omega
        rw [List.getElem?_eq_none beyond]
        simp [present]
    · rw [ite_eq_right atRow]; simp [atRow]
  obtain ⟨landing,c,placed,landingPos,landInk⟩ := placeFerryDigit_runs high (w+1) top count digit
    (by simpa [Int.add_assoc] using highPos) oldTrack
  have placedInk (u v : Int) : landing.ink (u,v) =
      if (u,v) = (dst,top) then some (digitGlyph digit) else marked.ink (u,v) := by
    rw [landInk, highStable]
  obtain ⟨bottomRail,d,descended,boardPos,bottomInk⟩ :=
    descendGuide_runs landing (w+3) bottom top above (by simpa [Int.add_assoc] using landingPos)
      (fun v lo hi => by
        rw [placedInk, ite_eq_right (by intro h; have := congrArg Prod.fst h; simp at this; dsimp [dst] at this; omega),
          markedInk, ite_eq_right (by intro h; have := congrArg Prod.fst h; simp at this; dsimp [src,w] at this; omega)]
        exact ready.guide v lo hi)
  have notSource (u : Int) : bottomRail.ink (u,bottom) = input.ink (u,bottom) := by
    rw [bottomInk, placedInk, ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this; omega),
      markedInk, ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this; omega)]
  have marks (u : Int) (left : u ≤ -2) :
      (bottomRail.ink (u,bottom-1)).isSome = decide (-2-((count+1 : Nat) : Int) < u) := by
    rw [bottomInk, placedInk, ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this; omega), markedInk]
    by_cases here : u = src
    · rw [ite_eq_left (by rw [here]), decide_eq_true (by dsimp [src] at here; omega)]
      rfl
    · rw [ite_eq_right (fun h => here (congrArg Prod.fst h)), ready.marks u left]
      by_cases earlier : -2-(count : Int) < u
      · rw [decide_eq_true earlier, decide_eq_true (by omega)]
      · rw [decide_eq_false earlier, decide_eq_false (by dsimp [src] at here; omega)]
  obtain ⟨out,e,returned,pos,finalInk⟩ :=
    toDividend_runs bottomRail bottom digits (count+1) (by omega)
      (ready.source.congr notSource) marks boardPos
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 (-1)) 1 markBlank)
    (runs_then ⟨a,route⟩ (runs_then ⟨b,risen⟩
      (runs_then ⟨c,placed⟩ (runs_then ⟨d,descended⟩ ⟨e,returned⟩))))
  refine ⟨out,actions,ran,⟨pos,?_,?_,?_,?_,?_⟩,?_⟩
  · exact ready.source.congr (fun u => (congrFun finalInk _).trans (notSource u))
  · intro u h
    rw [finalInk]
    exact marks u h
  · rw [finalInk,bottomInk,placedInk,ite_eq_right,markedInk,ite_eq_right]
    · exact ready.markGap
    · intro eq
      have := congrArg Prod.fst eq
      simp at this
      dsimp [src] at this
      omega
    · intro eq
      have := congrArg Prod.snd eq
      simp at this
      omega
  · intro v lo hi
    rw [finalInk,bottomInk,placedInk,ite_eq_right,markedInk,ite_eq_right]
    · exact ready.guide v lo hi
    · intro h
      have := congrArg Prod.fst h
      simp at this
      dsimp [w,src] at this
      omega
    · intro h
      have := congrArg Prod.fst h
      simp at this
      dsimp [w,dst] at this
      omega
  · intro u left hi
    rw [finalInk,bottomInk,placedInk]
    by_cases atNew : u = dst
    · subst u
      rw [ite_eq_left rfl, ite_eq_left (by dsimp [dst,w]; omega)]
      have index : ((digits.length : Int)+1-dst).toNat = count := by dsimp [dst,w]; omega
      rw [index, List.getElem?_take, ite_eq_left (Nat.lt_succ_self _), List.getElem?_eq_getElem inside]
      rfl
    · rw [ite_eq_right (fun eq => atNew (congrArg Prod.fst eq)),markedInk,
        ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this; omega),ready.destination u left hi]
      split
      · rw [List.getElem?_take,List.getElem?_take]
        have notIndex : ((digits.length : Int)+1-u).toNat ≠ count := by
          dsimp [dst,w] at atNew
          omega
        by_cases i : ((digits.length : Int)+1-u).toNat < count
        · rw [ite_eq_left i, ite_eq_left (by omega)]
        · rw [ite_eq_right i, ite_eq_right (by omega)]
      · rfl

  · intro u v outside
    unfold FerryWrites at outside
    rw [finalInk,bottomInk,placedInk,ite_eq_right,markedInk,ite_eq_right]
    · intro hit
      have ⟨left,row⟩ := Prod.mk.inj hit
      dsimp [src] at left
      omega
    · intro hit
      have ⟨left,row⟩ := Prod.mk.inj hit
      dsimp [dst,w] at left
      omega

/-- The complete digit sweep ends with every written GCD digit copied. -/
theorem ferryAll_runs (input : Board limits) (bottom top : Int) (digits : List Digit)
    (above : bottom < top) (ready : FerryState input bottom top digits 0) :
    ∃ out actions, Runs (forDigits (offset 0 0) ferryDigit) input (out,true) actions ∧
      FerryState out bottom top digits digits.length ∧
      (∀ u v, ¬ FerryWrites bottom top digits.length u v → out.ink (u,v) = input.ink (u,v)) := by
  let invariant (left : List Digit) (board : Board limits) :=
    ∃ n ≤ digits.length, left = digits.drop n ∧ FerryState board bottom top digits n ∧
      (∀ u v, ¬ FerryWrites bottom top digits.length u v → board.ink (u,v) = input.ink (u,v))
  have visible (left : List Digit) (board : Board limits) (active : invariant left board) :
      sample board (offset 0 0) = left.head?.map digitGlyph := by
    obtain ⟨n, _, remaining, state, _⟩ := active
    change board.ink (shift board.pos (0,0)) = _
    rw [state.cursor, show shift (-2-(n : Int),bottom) (0,0) = (-2-(n : Int),bottom) by simp [shift]]
    rw [show board.ink (-2-(n : Int),bottom) = _ from state.source.source n, remaining]
    simp [List.head?_eq_getElem?]
  have step (digit : Digit) (left : List Digit) (board : Board limits)
      (active : invariant (digit :: left) board) :
      ∃ out actions, Runs (ferryDigit digit) board (out,true) actions ∧ invariant left out := by
    obtain ⟨n, bound, remaining, state, oldFrame⟩ := active
    have inside : n < digits.length := by
      by_cases lt : n < digits.length
      · exact lt
      · have empty := List.drop_eq_nil_of_le (show digits.length ≤ n by omega)
        rw [empty] at remaining
        contradiction
    have head : digit = digits[n] := by
      have same := congrArg (fun row : List Digit => row[0]?) remaining
      simpa [List.getElem?_drop,List.getElem?_eq_getElem inside] using same
    have tail : left = digits.drop (n+1) := by
      have same := congrArg (List.drop 1) remaining
      simpa [List.drop_drop] using same
    obtain ⟨out, actions, ran, next, frame⟩ := ferryDigit_runs board bottom top digits n inside above state
    exact ⟨out,actions,head ▸ ran,⟨n+1,by omega,tail,next,fun u v outside => (frame u v outside).trans (oldFrame u v outside)⟩⟩
  obtain ⟨out,actions,ran,done⟩ := forDigits_runs (offset 0 0) ferryDigit invariant visible step
    digits input ⟨0,Nat.zero_le _,by simp,ready,fun _ _ _ => rfl⟩
  obtain ⟨n, bound, empty, final, frame⟩ := done
  have exactLength : n = digits.length := by
    have len := congrArg List.length empty
    simp at len
    omega
  exact ⟨out,actions,ran,by simpa [exactLength] using final,frame⟩

/-- The frame around a completed GCD supplies an unobstructed side guide. -/
structure FerryEntry (board : Board limits) (bottom top : Int) (digits : List Digit) : Prop where
  cursor : board.pos = ((digits.length : Int),bottom)
  source : FerrySource board bottom digits
  covered : InkGcd.Covered board ((digits.length : Int)-1) bottom top
  topMark : (board.ink ((digits.length : Int)-1,top)).isSome
  upper : ∀ v, top < v → v ≤ top+9 → board.ink ((digits.length : Int)-1,v) = none
  side : ∀ v, bottom-1 ≤ v → v ≤ top+5 → board.ink ((digits.length : Int)+3,v) = none
  clearance : ∀ v, bottom-4 ≤ v → v ≤ top+9 → board.ink ((digits.length : Int)+1,v) = none
  progress : ∀ u, u ≤ -1 → board.ink (u,bottom-1) = none
  landing : ∀ u, 1 ≤ u → u ≤ (digits.length : Int)+2 → board.ink (u,top+5) = none

/-- The GCD's written digits are recovered in reverse order on the upper landing. -/
theorem recoverDivisor_runs (input : Board limits) (bottom top : Int) (digits : List Digit)
    (widthPositive : 0 < digits.length) (height : bottom ≤ top)
    (ready : FerryEntry input bottom top digits) :
    ∃ out actions, Runs recoverDivisor input (out,true) actions ∧
      out.pos = ((digits.length : Int)+3,top+5) ∧
      (∀ i ≤ digits.length, out.ink (2+(i : Int),top+5) = digits.reverse[i]?.map digitGlyph) ∧
      (∀ v, bottom-1 ≤ v → v ≤ top+5 →
        (out.ink ((digits.length : Int)+3,v)).isSome = decide (bottom ≤ v ∧ v < top+5)) ∧
      ∀ u v, ¬ FerryWrites bottom (top+5) digits.length u v →
        ¬ (u = (digits.length : Int)+3 ∧ bottom ≤ v ∧ v < top+5) →
        out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  let x := w+3
  let landing := top+5
  obtain ⟨near,a,walked,inkA,posA⟩ := walkBy_runs east 3 input
  have nearPos : near.pos = (x,bottom) := by simp [posA,ready.cursor,shift,x,w]
  have nearCovered : InkGcd.Covered near (x-4) bottom top := by
    rw [show x-4=w-1 by dsimp [x]; omega]
    exact ready.covered.keep (fun site h => by simpa [inkA] using h)
  obtain ⟨upper,b,traced,upperPos,upperInk⟩ :=
    traceNorth_from_coverage near x bottom top height nearPos
      (fun v lo hi => by simpa [inkA] using ready.side v lo hi)
      (fun v lo hi => by simpa [inkA,show x-2=w+1 by dsimp [x]; omega] using ready.clearance v lo hi)
      nearCovered
      (by simpa [inkA,show x-4=w-1 by dsimp [x]; omega] using ready.topMark)
      (fun v lo hi => by simpa [inkA,show x-4=w-1 by dsimp [x]; omega] using ready.upper v lo hi)
  have rail (v : Int) (lo : bottom-1 ≤ v) (hi : v ≤ landing) : (upper.ink (x,v)).isSome = decide (bottom ≤ v ∧ v < landing) := by
    rw [upperInk,inkA]
    by_cases h : bottom ≤ v ∧ v < landing
    · simp [h,landing]
    · simp [h,landing,show input.ink (x,v) = none from ready.side v lo hi]
  obtain ⟨foot,c,descended,footPos,footInk⟩ :=
    descendGuide_runs upper x bottom landing (by dsimp [landing]; omega) upperPos rail
  have preserves (u v : Int) (different : u ≠ x) : foot.ink (u,v) = input.ink (u,v) := by
    rw [footInk,upperInk,inkA,ite_eq_right (fun h => different h.1)]
  have unchanged (u : Int) (within : u ≤ w) : foot.ink (u,bottom) = input.ink (u,bottom) :=
    preserves _ _ (by dsimp [x]; omega)
  have oldSource : FerrySource foot bottom digits :=
    ⟨fun i => (unchanged _ (by dsimp [w]; omega)).trans (ready.source.source i),
      (unchanged _ (by dsimp [w]; omega)).trans ready.source.gap,
      fun u lo hi => by rw [unchanged _ hi]; exact ready.source.right u lo hi⟩
  have oldMarks : CopiedPrefix foot bottom 0 := by
    intro u lo
    rw [preserves _ _ (by dsimp [x,w]; omega), ready.progress u (by omega)]
    simp [show ¬ -2 < u by omega]
  obtain ⟨first,d,atDigits,firstPos,firstInk⟩ :=
    toDividend_runs foot bottom digits 0 widthPositive oldSource oldMarks footPos
  have initial : FerryState first bottom landing digits 0 := by
    refine ⟨firstPos,oldSource.congr (fun u => congrFun firstInk _),?_ ,?_ ,?_ ,?_⟩
    · intro u lo
      rw [firstInk]
      exact oldMarks u lo
    · rw [firstInk, preserves _ _ (by dsimp [x,w]; omega), ready.progress _ (by omega)]
    · intro v lo hi
      rw [firstInk,footInk]
      exact rail v lo hi
    · intro u lo hi
      rw [firstInk,preserves _ _ (by dsimp [x,w]; omega),ready.landing u lo hi]
      simp
  obtain ⟨last,e,copied,finished,copyFrame⟩ := ferryAll_runs first bottom landing digits
    (by dsimp [landing]; omega) initial
  obtain ⟨left,f,rewound,leftPos,leftInk⟩ :=
    scanEast_runs last (-2-w) bottom (-2) (offset 1 (-1)) finished.cursor (by dsimp [w]; omega)
      (fun u lo hi => by
        change (last.ink (u+1,bottom+(-1))).isSome = _
        by_cases stop : u = -2
        · subst u
          simpa [Int.sub_eq_add_neg] using congrArg Option.isSome finished.markGap
        · rw [show bottom+(-1)=bottom-1 by omega, finished.marks _ (by omega)]
          simp [show -2-(digits.length : Int) < u+1 by dsimp [w] at lo; omega, show u < -2 by omega])
  obtain ⟨head,g,crossed,headInk,headPos⟩ := walkBy_runs east 2 left
  have headAt : head.pos = (0,bottom) := by simp [headPos,leftPos,shift]
  have headStable := headInk.trans leftInk
  obtain ⟨edge,h,scanned,edgePos,edgeInk⟩ :=
    scanEast_runs head 0 bottom w (offset 0 0) headAt (by dsimp [w]; omega)
      (fun u lo hi => by simpa [headStable] using finished.source.right u lo hi)
  obtain ⟨railBase,j,gained,railInk,railPos⟩ := walkBy_runs east 3 edge
  have railAt : railBase.pos = (x,bottom) := by simp [railPos,edgePos,shift,x]
  have stable := railInk.trans (edgeInk.trans headStable)
  obtain ⟨out,k,ascended,atTop,outInk⟩ :=
    ascendGuide_runs railBase x bottom landing (by dsimp [landing]; omega) railAt
      (fun v lo hi => by rw [stable,finished.guide _ (by omega) hi]; simp [lo])
  obtain ⟨actions,ran⟩ := runs_then ⟨a,walked⟩ (runs_then ⟨b,traced⟩
    (runs_then ⟨c,descended⟩ (runs_then ⟨d,atDigits⟩ (runs_then ⟨e,copied⟩
      (runs_then ⟨f,rewound⟩ (runs_then ⟨g,crossed⟩ (runs_then ⟨h,scanned⟩
        (runs_then ⟨j,gained⟩ ⟨k,ascended⟩))))))))
  refine ⟨out,actions,ran,atTop,?_,?_,?_⟩
  · intro i within
    rw [outInk,stable,finished.destination _ (by omega) (by omega),List.take_length]
    by_cases inside : i < digits.length
    · have index : ((digits.length : Int)+1-(2+(i : Int))).toNat = digits.length-1-i := by omega
      rw [ite_eq_left (by omega), index, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by simpa using inside), List.getElem_reverse]
    · have equal : i = digits.length := by omega
      subst i
      rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp)]
      rfl
  · intro v lo hi
    rw [outInk,stable]
    exact finished.guide v lo hi
  · intro u v noFerry noGuide
    rw [outInk,stable,copyFrame _ _ noFerry,firstInk,footInk,upperInk,inkA,ite_eq_right noGuide]

end Grade4.InkReduction
