import InkReductionSecondDividend

/-! Carry the saved numerator beside the denominator's final landing. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs south)
open InkGcd (seq scan)

private theorem flags (a b : Prop) [Decidable a] [Decidable b] (same : a ↔ b) :
    decide a = decide b := by
  by_cases yes : a
  · simp [yes,same.mp yes]
  · simp [yes,show ¬ b from fun h => yes (same.mpr h)]

/-- The second stage has the measured ruler and the seeded remainder row. -/
structure SecondCorridor (board : Board limits) (seam y : Int) (width : Nat) : Prop where
  ruler : SecondRuler board seam y width
  lane : ∀ u : Int, seam+(width : Int)+4 ≤ u → u ≤ seam+2*(width : Int)+5 →
    (board.ink (u,y)).isSome = decide (seam+(width : Int)+5 ≤ u ∧ u < seam+2*(width : Int)+5)

theorem SecondCorridor.congr {board out : Board limits} {seam y : Int} {width : Nat}
    (ready : SecondCorridor board seam y width)
    (same : ∀ u v, v = y ∨ v = y+3 → out.ink (u,v) = board.ink (u,v)) :
    SecondCorridor out seam y width :=
  ⟨fun u lo hi => by rw [same _ _ (Or.inr rfl)]; exact ready.ruler u lo hi,
    fun u lo hi => by rw [same _ _ (Or.inl rfl)]; exact ready.lane u lo hi⟩

def crossSecondStage : Code limits :=
  seq [toStage,scan (offset 0 0) east,walkBy east 3]

def returnSecondStage : Code limits :=
  seq [walkBy west 4,leftEnd,fromSecondStage]

theorem crossSecondStage_runs (input : Board limits) (seam y : Int) (width : Nat)
    (cursor : input.pos = (seam,y)) (ready : SecondCorridor input seam y width) :
    ∃ out actions, Runs crossSecondStage input (out,true) actions ∧
      out.pos = (seam+2*(width : Int)+8,y) ∧ out.ink = input.ink := by
  let w := (width : Int)
  obtain ⟨inside,a,entered,insidePos,insideInk⟩ :=
    toSecondStage_runs input seam y width cursor ready.ruler
  obtain ⟨edge,b,scanned,edgePos,edgeInk⟩ :=
    scanEast_runs inside (seam+w+5) y (seam+2*w+5) (offset 0 0) insidePos (by dsimp [w]; omega)
      (fun u lo hi => by
        change (inside.ink (u+0,y+0)).isSome = _
        rw [Int.add_zero,Int.add_zero,insideInk,ready.lane _ (by omega) hi]
        exact flags _ _ (by omega))
  obtain ⟨out,c,walked,ink,pos⟩ := walkBy_runs east 3 edge
  obtain ⟨actions,ran⟩ := runs_then ⟨a,entered⟩ (runs_then ⟨b,scanned⟩ ⟨c,walked⟩)
  exact ⟨out,actions,by simpa [crossSecondStage,seq,append_stop] using ran,
    by simp [pos,edgePos,shift,w]; omega,ink.trans (edgeInk.trans insideInk)⟩

theorem returnSecondStage_runs (input : Board limits) (seam y : Int) (width : Nat)
    (positive : 0 < width) (cursor : input.pos = (seam+2*(width : Int)+8,y))
    (ready : SecondCorridor input seam y width) :
    ∃ out actions, Runs returnSecondStage input (out,true) actions ∧
      out.pos = (seam,y) ∧ out.ink = input.ink := by
  let w := (width : Int)
  obtain ⟨edge,a,walked,edgeInk,edgePos⟩ := walkBy_runs west 4 input
  have atRight : edge.pos = (seam+2*w+4,y) := by simp [edgePos,cursor,shift,w]; omega
  obtain ⟨inside,b,scanned,insidePos,insideInk⟩ :=
    scanWest_runs edge (seam+2*w+4) y (seam+w+5) (offset (-1) 0) atRight (by dsimp [w]; omega)
      (fun u lo hi => by
        change (edge.ink (u+(-1),y+0)).isSome = _
        rw [Int.add_zero,edgeInk,ready.lane _ (by omega) (by omega)]
        exact flags _ _ (by omega))
  have stable := insideInk.trans edgeInk
  obtain ⟨out,c,returned,outPos,outInk⟩ :=
    fromSecondStage_runs inside seam y width insidePos
      (fun u lo hi => by rw [stable]; exact ready.ruler u lo hi)
  obtain ⟨actions,ran⟩ := runs_then ⟨a,walked⟩ (runs_then ⟨b,scanned⟩ ⟨c,returned⟩)
  exact ⟨out,actions,by simpa [returnSecondStage,leftEnd,seq,append_stop] using ran,
    outPos,outInk.trans stable⟩

/-- The saved numerator and its final adjacent answer row. -/
structure AlignState (board : Board limits) (seam y : Int) (digits : List Digit) (count : Nat) : Prop where
  cursor : board.pos = (seam+2+(count : Int),y+5)
  old : ∀ i ≤ digits.length, board.ink (seam+2+(i : Int),y+5) = digits[i]?.map digitGlyph
  oldGap : board.ink (seam+1,y+5) = none
  progress : ∀ i : Nat, i ≤ digits.length →
    (board.ink (seam+2+(i : Int),y+6)).isSome = decide (i < count)
  progressGap : board.ink (seam+1,y+6) = none
  corridor : SecondCorridor board seam y digits.length
  new : ∀ i : Nat, i ≤ digits.length →
    board.ink (seam+2*(digits.length : Int)+10+(i : Int),y+6) = (digits.take count)[i]?.map digitGlyph
  newGap : board.ink (seam+2*(digits.length : Int)+9,y+6) = none

def AlignWrites (seam y : Int) (width : Nat) (u v : Int) : Prop :=
  v = y+6 ∧ ((seam+2 ≤ u ∧ u < seam+2+(width : Int)) ∨
    (seam+2*(width : Int)+10 ≤ u ∧ u < seam+3*(width : Int)+10))

theorem moveNumeratorDigit_runs (input : Board limits) (seam y : Int) (digits : List Digit)
    (n : Nat) (inside : n < digits.length) (ready : AlignState input seam y digits n) :
    ∃ out actions, Runs (moveNumeratorDigit digits[n]) input (out,true) actions ∧
      AlignState out seam y digits (n+1) ∧
      ∀ u v, ¬ AlignWrites seam y digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  let source := seam+2+(n : Int)
  let nextSeam := seam+2*w+8
  let target := nextSeam+2
  let dest := target+(n : Int)
  have markBlank : sample input (offset 0 1) = none := by
    have absent := ready.progress n (by omega)
    change (input.ink (source,y+6)).isSome = _ at absent
    have address : shift input.pos (0,1) = (source,y+6) := by simp [ready.cursor,shift,source]; omega
    change input.ink (shift input.pos (0,1)) = none
    rw [address]
    simpa using absent
  let marked := write input (offset 0 1) (digitGlyph 1)
  have markedInk (u v : Int) : marked.ink (u,v) =
      if (u,v) = (source,y+6) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked,write,ready.cursor,source,shift,show y+5+1=y+6 by omega]
  have offMark (u v : Int) (outside : v ≠ y+6) : marked.ink (u,v) = input.ink (u,v) := by
    rw [markedInk,ite_eq_right (fun h => outside (congrArg Prod.snd h))]
  obtain ⟨left,a,rewound,leftPos,leftInk⟩ :=
    scanWest_runs marked source (y+5) (seam+2) (offset (-1) 0) ready.cursor
      (by dsimp [source]; omega) (fun u lo hi => by
        change (marked.ink (u+(-1),y+5+0)).isSome = _
        rw [Int.add_zero,offMark _ _ (by omega)]
        by_cases gap : u = seam+2
        · subst u
          rw [show seam+2+(-1)=seam+1 by omega,ready.oldGap]
          simp
        · let i := (u-1-(seam+2)).toNat
          have address : u+(-1)=seam+2+(i : Int) := by dsimp [i]; omega
          have within : i < digits.length := by dsimp [i,source] at *; omega
          rw [address,ready.old i (by omega),List.getElem?_eq_getElem within]
          simp [show seam+2 < u by omega])
  obtain ⟨leftHigh,b,leftward,inkB,posB⟩ := walkBy_runs west 2 left
  obtain ⟨base,c,lowered,inkC,posC⟩ := walkBy_runs south 5 leftHigh
  have atBase : base.pos = (seam,y) := by simp [posC,posB,leftPos,shift]; exact ⟨by omega,by omega⟩
  have moved := inkC.trans (inkB.trans leftInk)
  have corridor := ready.corridor.congr (fun u v h => by rw [moved,offMark _ _ (by omega)])
  obtain ⟨edge,d,across,edgePos,edgeInk⟩ := crossSecondStage_runs base seam y digits.length atBase corridor
  obtain ⟨corner,e,risen,inkE,posE⟩ := walkBy_runs north 5 edge
  obtain ⟨landing,f,landed,inkF,posF⟩ := walkBy_runs east 2 corner
  have atLanding : landing.pos = (target,y+5) := by simp [posF,posE,edgePos,shift,target,nextSeam,w]
  have stable := inkF.trans (inkE.trans (edgeInk.trans moved))
  have present (i : Nat) (within : i ≤ digits.length) :
      landing.ink (target+(i : Int),y+6) = (digits.take n)[i]?.map digitGlyph := by
    rw [stable,markedInk,ite_eq_right]
    · have address : target=seam+2*(digits.length : Int)+10 := by dsimp [target,nextSeam,w]; omega
      rw [address]
      exact ready.new i within
    · intro hit
      have eq := congrArg Prod.fst hit
      change target+(i : Int)=source at eq
      dsimp [target,nextSeam,w,source] at eq
      omega
  obtain ⟨blank,g,empty,blankPos,blankInk⟩ :=
    scanEast_runs landing target (y+5) dest (offset 0 1) atLanding (by dsimp [dest]; omega)
      (fun u lo hi => by
        let i := (u-target).toNat
        have addr : u=target+(i : Int) := by dsimp [i]; omega
        have within : i ≤ digits.length := by dsimp [i,dest] at *; omega
        change (landing.ink (u+0,y+5+1)).isSome = _
        rw [Int.add_zero,show y+5+1=y+6 by omega,addr,present i within,List.getElem?_take]
        by_cases h : i < n
        · rw [ite_eq_left h,List.getElem?_eq_getElem (by omega)]
          simp [show target+(i : Int) < dest by dsimp [dest]; omega]
        · simp [h,show ¬ target+(i : Int) < dest by dsimp [dest]; omega])
  have destBlank : sample blank (offset 0 1) = none := by
    change blank.ink (shift blank.pos (0,1)) = none
    rw [blankPos,show shift (dest,y+5) (0,1)=(dest,y+6) by simp [shift]; omega,blankInk,
      show dest=target+(n : Int) by rfl,present _ (by omega),List.getElem?_take,ite_eq_right (by omega)]
    rfl
  let written := write blank (offset 0 1) (digitGlyph digits[n])
  have writtenInk (u v : Int) : written.ink (u,v) =
      if (u,v) = (dest,y+6) then some (digitGlyph digits[n]) else marked.ink (u,v) := by
    simp [written,write,blankPos,shift,blankInk,stable,show y+5+1=y+6 by omega]
  have changed (i : Nat) (within : i ≤ digits.length) :
      written.ink (target+(i : Int),y+6) = (digits.take (n+1))[i]?.map digitGlyph := by
    rw [writtenInk]
    by_cases h : i = n
    · subst i
      rw [ite_eq_left rfl,List.getElem?_take,ite_eq_left (by omega),List.getElem?_eq_getElem inside]
      rfl
    · rw [ite_eq_right (by intro hit; have eq := congrArg Prod.fst hit; change target+(i : Int)=dest at eq; dsimp [dest] at eq; omega)]
      have copy := present i within
      rw [stable] at copy
      rw [copy,List.getElem?_take,List.getElem?_take]
      by_cases prior : i < n
      · simp only [prior,ite_true,show i < n+1 by omega]
      · simp only [prior,ite_false,show ¬ i < n+1 by omega]
  have newBlank : written.ink (target-1,y+6) = none := by
    rw [writtenInk,ite_eq_right,markedInk,ite_eq_right]
    · rw [show target-1=seam+2*(digits.length : Int)+9 by dsimp [target,nextSeam,w]; omega]
      exact ready.newGap
    · intro hit
      have eq := congrArg Prod.fst hit
      change target-1=source at eq
      dsimp [target,nextSeam,w,source] at eq
      omega
    · intro hit
      have eq := congrArg Prod.fst hit
      change target-1=dest at eq
      dsimp [dest] at eq
      omega
  obtain ⟨rest,h,found,restPos,restInk⟩ :=
    scanWest_runs written dest (y+5) target (offset (-1) 1) blankPos (by dsimp [dest]; omega)
      (fun u lo hi => by
        change (written.ink (u+(-1),y+5+1)).isSome = _
        rw [show y+5+1=y+6 by omega]
        by_cases gap : u = target
        · subst u
          rw [show target+(-1)=target-1 by omega,newBlank]
          simp
        · let i := (u-1-target).toNat
          have addr : u+(-1)=target+(i : Int) := by dsimp [i]; omega
          have within : i < (digits.take (n+1)).length := by
            simp
            dsimp [i,dest] at *
            omega
          rw [addr,changed i (by simp at within; omega),List.getElem?_eq_getElem within]
          simp [show target < u by omega])
  obtain ⟨rightHigh,j,rightWard,inkJ,posJ⟩ := walkBy_runs west 2 rest
  obtain ⟨rightLow,k,rightDown,inkK,posK⟩ := walkBy_runs south 5 rightHigh
  have atRight : rightLow.pos = (nextSeam,y) := by rw [posK,posJ,restPos]; simp [shift,target]; exact ⟨by omega,by omega⟩
  have afterPlacement := inkK.trans (inkJ.trans restInk)
  have unmodified (u v : Int) (outside : v ≠ y+6) : written.ink (u,v) = input.ink (u,v) := by
    rw [writtenInk,ite_eq_right (fun h => outside (congrArg Prod.snd h)),offMark _ _ outside]
  obtain ⟨back,l,crossedBack,backPos,backInk⟩ :=
    returnSecondStage_runs rightLow seam y digits.length (by omega) atRight
      (ready.corridor.congr (fun u v h => by rw [afterPlacement,unmodified _ _ (by omega)]))
  obtain ⟨high,m,rose,inkM,posM⟩ := walkBy_runs north 5 back
  obtain ⟨first,o,acrossOld,inkO,posO⟩ := walkBy_runs east 2 high
  have atFirst : first.pos = (seam+2,y+5) := by simp [posO,posM,backPos,shift]
  have toOriginal := inkO.trans (inkM.trans (backInk.trans afterPlacement))
  have nextProgress (i : Nat) (within : i ≤ digits.length) :
      (written.ink (seam+2+(i : Int),y+6)).isSome = decide (i < n+1) := by
    rw [writtenInk,ite_eq_right,markedInk]
    · by_cases markedNow : i = n
      · subst i
        rw [ite_eq_left rfl]
        simp
      · rw [ite_eq_right,ready.progress i within]
        · exact flags _ _ (by omega)
        · intro hit
          have eq := congrArg Prod.fst hit
          change seam+2+(i : Int)=source at eq
          dsimp [source] at eq
          omega
    · intro hit
      have eq := congrArg Prod.fst hit
      change seam+2+(i : Int)=dest at eq
      dsimp [dest,target,nextSeam,w] at eq
      omega
  obtain ⟨out,p,next,finalPos,finalInk⟩ :=
    scanEast_runs first (seam+2) (y+5) (source+1) (offset 0 1) atFirst
      (by dsimp [source]; omega) (fun u lo hi => by
        let i := (u-(seam+2)).toNat
        have addr : u=seam+2+(i : Int) := by dsimp [i]; omega
        have within : i ≤ digits.length := by dsimp [i,source] at *; omega
        change (first.ink (u+0,y+5+1)).isSome = _
        rw [Int.add_zero,show y+5+1=y+6 by omega,toOriginal,addr,nextProgress i within]
        exact flags _ _ (by dsimp [source]; omega))
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 1) 1 markBlank)
    (runs_then ⟨a,rewound⟩ (runs_then ⟨b,leftward⟩ (runs_then ⟨c,lowered⟩
      (runs_then ⟨d,across⟩ (runs_then ⟨e,risen⟩ (runs_then ⟨f,landed⟩
        (runs_then ⟨g,empty⟩ (runs_then (stampAt_runs blank (offset 0 1) digits[n] destBlank)
          (runs_then ⟨h,found⟩ (runs_then ⟨j,rightWard⟩ (runs_then ⟨k,rightDown⟩
            (runs_then ⟨l,crossedBack⟩ (runs_then ⟨m,rose⟩ (runs_then ⟨o,acrossOld⟩ ⟨p,next⟩))))))))))))))
  have stableFinal := finalInk.trans toOriginal
  refine ⟨out,actions,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [moveNumeratorDigit,crossSecondStage,returnSecondStage,leftEnd,seq,append_assoc,append_stop,append] using ran
  · simpa [source,show seam+2+(n : Int)+1=seam+2+((n+1 : Nat) : Int) by omega] using finalPos
  · intro i hi
    rw [stableFinal,unmodified _ _ (by omega)]
    exact ready.old i hi
  · rw [stableFinal,unmodified _ _ (by omega)]
    exact ready.oldGap
  · intro i within
    rw [stableFinal]
    exact nextProgress i within
  · rw [stableFinal,writtenInk,ite_eq_right,markedInk,ite_eq_right]
    · exact ready.progressGap
    · intro h
      have eq := congrArg Prod.fst h
      change seam+1=source at eq
      dsimp [source] at eq
      omega
    · intro h
      have eq := congrArg Prod.fst h
      change seam+1=dest at eq
      dsimp [dest,target,nextSeam,w] at eq
      omega
  · exact ready.corridor.congr (fun u v h => by rw [stableFinal,unmodified _ _ (by omega)])
  · intro i hi
    rw [stableFinal,show seam+2*(digits.length : Int)+10=target by dsimp [target,nextSeam,w]; omega]
    exact changed i hi
  · rw [stableFinal,show seam+2*(digits.length : Int)+9=target-1 by dsimp [target,nextSeam,w]; omega]
    exact newBlank
  · intro u v outside
    unfold AlignWrites at outside
    rw [stableFinal,writtenInk,ite_eq_right,markedInk,ite_eq_right]
    · intro hit
      have ⟨col,row⟩ := Prod.mk.inj hit
      dsimp [source] at col
      omega
    · intro hit
      have ⟨col,row⟩ := Prod.mk.inj hit
      dsimp [dest,target,nextSeam,w] at col
      omega

theorem alignNumerator_runs (input : Board limits) (seam y : Int) (digits : List Digit)
    (cursor : input.pos = (seam+(digits.length : Int)+5,y))
    (ready : AlignState {input with pos := (seam+2,y+5)} seam y digits 0) :
    ∃ out actions, Runs alignNumerator input (out,true) actions ∧ out.pos = input.pos ∧
      (∀ i ≤ digits.length,
        out.ink (seam+2*(digits.length : Int)+10+(i : Int),y+6) = digits[i]?.map digitGlyph) ∧
      out.ink (seam+2*(digits.length : Int)+9,y+6) = none ∧
      ∀ u v, ¬ AlignWrites seam y digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  obtain ⟨base,a,back,basePos,baseInk⟩ :=
    fromSecondStage_runs input seam y digits.length cursor ready.corridor.ruler
  obtain ⟨high,b,risen,inkB,posB⟩ := walkBy_runs north 5 base
  obtain ⟨first,c,crossed,inkC,posC⟩ := walkBy_runs east 2 high
  have atFirst : first.pos = (seam+2,y+5) := by simp [posC,posB,basePos,shift]
  have initialInk := inkC.trans (inkB.trans baseInk)
  have equal : first = {input with pos := (seam+2,y+5)} :=
    (Board.mk.injEq ..).mpr ⟨initialInk,atFirst⟩
  let invariant (i : Nat) (board : Board limits) :=
    AlignState board seam y digits i ∧
      ∀ u v, ¬ AlignWrites seam y digits.length u v → board.ink (u,v) = input.ink (u,v)
  have initial : invariant 0 first := ⟨equal ▸ ready,fun _ _ _ => congrFun initialInk _⟩
  have visible (i : Nat) (within : i ≤ digits.length) (board : Board limits) (state : invariant i board) :
      sample board (offset 0 0) = digits[i]?.map digitGlyph := by
    simpa [sample,shift,state.1.cursor] using state.1.old i within
  have step (i : Nat) (inside : i < digits.length) (board : Board limits) (state : invariant i board) :
      ∃ out actions, Runs (moveNumeratorDigit digits[i]) board (out,true) actions ∧ invariant (i+1) out := by
    obtain ⟨out,actions,ran,next,frame⟩ := moveNumeratorDigit_runs board seam y digits i inside state.1
    exact ⟨out,actions,ran,next,fun u v h => (frame _ _ h).trans (state.2 _ _ h)⟩
  obtain ⟨last,d,carried,state,frame⟩ :=
    forDigits_indexed_runs (offset 0 0) moveNumeratorDigit digits invariant visible step first initial
  obtain ⟨left,e,rewound,leftPos,leftInk⟩ :=
    scanWest_runs last (seam+2+(digits.length : Int)) (y+5) (seam+2) (offset (-1) 1)
      state.cursor (by omega) (fun u lo hi => by
        change (last.ink (u+(-1),y+5+1)).isSome = _
        rw [show y+5+1=y+6 by omega]
        by_cases gap : u = seam+2
        · subst u
          rw [show seam+2+(-1)=seam+1 by omega,state.progressGap]
          simp
        · let i := (u-1-(seam+2)).toNat
          have addr : u+(-1)=seam+2+(i : Int) := by dsimp [i]; omega
          have within : i < digits.length := by dsimp [i]; omega
          rw [addr,state.progress i (by omega)]
          simp [within,show seam+2 < u by omega])
  obtain ⟨highBack,f,crossedBack,inkF,posF⟩ := walkBy_runs west 2 left
  obtain ⟨baseBack,g,lowered,inkG,posG⟩ := walkBy_runs south 5 highBack
  have atBase : baseBack.pos = (seam,y) := by simp [posG,posF,leftPos,shift]; exact ⟨by omega,by omega⟩
  have stable := inkG.trans (inkF.trans leftInk)
  obtain ⟨out,h,returned,outPos,outInk⟩ :=
    toSecondStage_runs baseBack seam y digits.length atBase
      (fun u lo hi => by rw [stable]; exact state.corridor.ruler u lo hi)
  obtain ⟨actions,ran⟩ := runs_then ⟨a,back⟩ (runs_then ⟨b,risen⟩
    (runs_then ⟨c,crossed⟩ (runs_then ⟨d,carried⟩
      (runs_then ⟨e,rewound⟩ (runs_then ⟨f,crossedBack⟩ (runs_then ⟨g,lowered⟩ ⟨h,returned⟩))))))
  have finalInk := outInk.trans stable
  refine ⟨out,actions,by simpa [alignNumerator,seq,append_stop] using ran,outPos.trans cursor.symm,?_,?_,?_⟩
  · intro i hi
    rw [finalInk,state.new i hi,List.take_length]
  · rw [finalInk]
    exact state.newGap
  · intro u v outside
    rw [finalInk]
    exact frame _ _ outside

end Grade4.InkReduction
