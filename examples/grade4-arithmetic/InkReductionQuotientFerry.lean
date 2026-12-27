import InkReductionRecovered

/-! Carrying the written quotient from its terminal band to the answer row. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs south)
open InkGcd (seq scan)

/-- The source quotient faces west. Its progress row is one place above it. -/
structure QuotientSource (board : Board limits) (head bottom : Int) (digits : List Digit) : Prop where
  payload : ∀ i : Nat, i ≤ digits.length →
    board.ink (head-2-(i : Int),bottom+1) = digits[i]?.map digitGlyph
  gap : board.ink (head-1,bottom+1) = none
  right : ∀ u : Int, head-1 ≤ u → u ≤ head+(digits.length : Int) →
    (board.ink (u,bottom)).isSome = decide (head ≤ u ∧ u < head+(digits.length : Int))

private theorem QuotientSource.congr {board out : Board limits} {head bottom : Int}
    {digits : List Digit} (source : QuotientSource board head bottom digits)
    (same : ∀ u v, v = bottom ∨ v = bottom+1 → out.ink (u,v) = board.ink (u,v)) :
    QuotientSource out head bottom digits :=
  ⟨fun i hi => (same _ _ (by omega)).trans (source.payload i hi),
    (same _ _ (by omega)).trans source.gap,
    fun u lo hi => by rw [same _ _ (by omega)]; exact source.right u lo hi⟩

def QuotientMarks (board : Board limits) (head bottom : Int) (width count : Nat) : Prop :=
  ∀ u : Int, head-2-(width : Int) ≤ u → u ≤ head-1 →
    (board.ink (u,bottom+2)).isSome =
      decide (head-2-(count : Int) < u ∧ u ≤ head-2)

theorem toQuotient_runs (input : Board limits) (head bottom : Int) (digits : List Digit)
    (count : Nat) (within : count ≤ digits.length) (positive : 0 < digits.length)
    (ready : QuotientSource input head bottom digits)
    (marks : QuotientMarks input head bottom digits.length count)
    (cursor : input.pos = (head+(digits.length : Int)+3,bottom)) :
    ∃ out actions, Runs toQuotient input (out,true) actions ∧
      out.pos = (head-2-(count : Int),bottom+1) ∧ out.ink = input.ink := by
  let w := (digits.length : Int)
  obtain ⟨right,a,walked,inkA,posA⟩ := walkBy_runs west 4 input
  have atRight : right.pos = (head+w-1,bottom) := by
    simp [posA,cursor,shift,w]
    omega
  obtain ⟨edge,b,scanned,edgePos,inkB⟩ :=
    scanWest_runs right (head+w-1) bottom head (offset (-1) 0) atRight (by dsimp [w]; omega)
      (fun u lo hi => by
        change (right.ink (u+(-1),bottom+0)).isSome = _
        rw [inkA,Int.add_zero,ready.right _ (by omega) (by dsimp [w] at hi; omega)]
        have eq : head ≤ u+(-1) ∧ u+(-1) < head+(digits.length : Int) ↔ head < u := by
          dsimp [w] at hi
          omega
        simp only [eq])
  obtain ⟨high,c,risen,inkC,posC⟩ := walkBy_runs north 1 edge
  obtain ⟨start,d,crossed,inkD,posD⟩ := walkBy_runs west 2 high
  have startPos : start.pos = (head-2,bottom+1) := by simp [posD,posC,edgePos,shift]; omega
  have oldInk := inkD.trans (inkC.trans (inkB.trans inkA))
  obtain ⟨out,e,arrived,atSource,inkE⟩ :=
    scanWest_runs start (head-2) (bottom+1) (head-2-(count : Int)) (offset 0 1)
      startPos (by omega) (fun u lo hi => by
        change (start.ink (u+0,bottom+1+1)).isSome = _
        rw [oldInk,Int.add_zero,show bottom+1+1=bottom+2 by omega,
          marks _ (by omega) (by omega)]
        simp [hi])
  obtain ⟨actions,ran⟩ := runs_then ⟨a,walked⟩ (runs_then ⟨b,scanned⟩
    (runs_then ⟨c,risen⟩ (runs_then ⟨d,crossed⟩ ⟨e,arrived⟩)))
  exact ⟨out,actions,ran,atSource,inkE.trans oldInk⟩

private def leaveQuotient (p : Offset limits) : Code limits :=
  seq [scan p east, walkBy east 2, .move south .stop,
    scan (offset 0 0) east, walkBy east 3]

/-- Follow a completed source row or its progress marks to the right-hand guide. -/
private theorem leaveQuotient_runs (input : Board limits) (head bottom : Int) (digits : List Digit)
    (start : Int)
    (p : Offset limits) (ordered : start ≤ head-2)
    (cursor : input.pos = (start,bottom+1))
    (ready : QuotientSource input head bottom digits)
    (sensed : ∀ u : Int, start ≤ u → u ≤ head-2 →
      (input.ink (u+p.val.1,bottom+1+p.val.2)).isSome = decide (u < head-2)) :
    ∃ out actions, Runs (leaveQuotient p) input (out,true) actions ∧
      out.pos = (head+(digits.length : Int)+3,bottom) ∧ out.ink = input.ink := by
  obtain ⟨edge,a,looked,posA,inkA⟩ :=
    scanEast_runs input start (bottom+1) (head-2) p cursor ordered sensed
  obtain ⟨gap,b,across,inkB,posB⟩ := walkBy_runs east 2 edge
  obtain ⟨down,c,dropped,inkC,posC⟩ := walkBy_runs south 1 gap
  have atHead : down.pos = (head,bottom) := by
    simp [posC,posB,posA,shift]
    omega
  have saved := inkC.trans (inkB.trans inkA)
  obtain ⟨right,d,scanned,posD,inkD⟩ :=
    scanEast_runs down head bottom (head+(digits.length : Int)) (offset 0 0) atHead (by omega)
      (fun u lo hi => by
        change (down.ink (u+0,bottom+0)).isSome = _
        rw [saved,Int.add_zero,Int.add_zero,ready.right _ (by omega) hi]
        simp [lo])
  obtain ⟨out,e,walked,inkE,posE⟩ := walkBy_runs east 3 right
  have arrived : out.pos = (head+(digits.length : Int)+3,bottom) := by simp [posE,posD,shift]
  obtain ⟨actions,ran⟩ := runs_then ⟨a,looked⟩ (runs_then ⟨b,across⟩
    (runs_then ⟨c,dropped⟩ (runs_then ⟨d,scanned⟩ ⟨e,walked⟩)))
  exact ⟨out,actions,ran,arrived,inkE.trans (inkD.trans saved)⟩

private theorem quotientRightEnd {input : Board limits} {head bottom : Int} {digits : List Digit}
    (ready : QuotientSource input head bottom digits) (u : Int)
    (lo : head-2-(digits.length : Int) ≤ u) (hi : u ≤ head-2) :
    (input.ink (u+1,bottom+1)).isSome = decide (u < head-2) := by
  by_cases edge : u = head-2
  · subst u
    rw [show head-2+1=head-1 by omega,ready.gap]
    simp
  · let j := (head-2-(u+1)).toNat
    have address : head-2-(j : Int) = u+1 := by dsimp [j]; omega
    have bound : j < digits.length := by dsimp [j]; omega
    have cell := ready.payload j (by omega)
    rw [address,List.getElem?_eq_getElem bound] at cell
    rw [cell]
    simp [show u < head-2 by omega]

/-- The destination fills eastward as the source is read westward. -/
structure QuotientFerryState (input : Board limits) (head bottom top : Int)
    (digits : List Digit) (count : Nat) : Prop where
  cursor : input.pos = (head-2-(count : Int),bottom+1)
  source : QuotientSource input head bottom digits
  marks : QuotientMarks input head bottom digits.length count
  guide : ∀ v, bottom-1 ≤ v → v ≤ top →
    (input.ink (head+(digits.length : Int)+3,v)).isSome = decide (bottom ≤ v ∧ v < top)
  landing : ∀ i : Nat, i ≤ digits.length →
    input.ink (head+(digits.length : Int)+5+(i : Int),top) =
      (digits.take count)[i]?.map digitGlyph
  landingGap : input.ink (head+(digits.length : Int)+4,top) = none

def QuotientFerryWrites (head bottom top : Int) (width : Nat) (u v : Int) : Prop :=
  (v = bottom+2 ∧ head-2-(width : Int) < u ∧ u ≤ head-2) ∨
    (v = top ∧ head+(width : Int)+5 ≤ u ∧ u < head+2*(width : Int)+5)

private theorem ferryQuotientDigit_runs (input : Board limits) (head bottom top : Int)
    (digits : List Digit) (count : Nat) (inside : count < digits.length)
    (above : bottom+2 < top) (state : QuotientFerryState input head bottom top digits count) :
    ∃ out actions, Runs (ferryNumerator digits[count]) input (out,true) actions ∧
      QuotientFerryState out head bottom top digits (count+1) ∧
      ∀ u v, ¬ QuotientFerryWrites head bottom top digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  let guide := head+w+3
  let start := guide+2
  have startAddress : start = head+(digits.length : Int)+5 := by dsimp [start,guide,w]; omega
  let source := head-2-(count : Int)
  let dest := start+(count : Int)
  let digit := digits[count]
  have sourcePos : input.pos = (source,bottom+1) := state.cursor
  have markBlank : sample input (offset 0 1) = none := by
    have absent := state.marks source (by dsimp [source]; omega) (by dsimp [source]; omega)
    simp [source] at absent
    have translated : sample input (offset 0 1) = input.ink (source,bottom+2) := by
      simp [sample,sourcePos,shift,show bottom+1+1=bottom+2 by omega]
    rw [translated]
    simpa [source] using absent
  let marked := write input (offset 0 1) (digitGlyph 1)
  have markEffect (u v : Int) : marked.ink (u,v) =
      if (u,v) = (source,bottom+2) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked,write,sourcePos,shift,show bottom+1+1=bottom+2 by omega]
  have onlyMark (u v : Int) (different : v ≠ bottom+2) : marked.ink (u,v) = input.ink (u,v) := by
    rw [markEffect,ite_eq_right (fun h => different (congrArg Prod.snd h))]
  have markedSource := state.source.congr (fun u v h => onlyMark u v (by omega))
  obtain ⟨near, a, departed, nearPos, inkA⟩ :=
    leaveQuotient_runs marked head bottom digits source (offset 1 0)
      (by dsimp [source]; omega) sourcePos markedSource
      (fun u lo hi => by
        change (marked.ink (u+1,bottom+1+0)).isSome = _
        rw [Int.add_zero]
        exact quotientRightEnd markedSource u (by dsimp [source] at lo; omega) hi)
  have liveGuide (v : Int) (lo : bottom-1 ≤ v) (hi : v ≤ top) :
      (near.ink (guide,v)).isSome = decide (bottom ≤ v ∧ v < top) := by
    rw [inkA,markEffect,ite_eq_right, state.guide _ lo hi]
    intro h
    have cols := congrArg Prod.fst h
    change guide = source at cols
    dsimp [guide,source,w] at cols
    omega
  obtain ⟨upper,b,risen,upperPos,inkB⟩ :=
    ascendGuide_runs near guide bottom top (by omega) nearPos
      (fun v lo hi => by rw [liveGuide _ (by omega) hi]; simp [lo])
  obtain ⟨landing,c,crossed,inkC,landingPos⟩ := walkBy_runs east 2 upper
  have startPos : landing.pos = (start,top) := by simp [landingPos,upperPos,shift,start]
  have beforeWrite := inkC.trans (inkB.trans inkA)
  have originalLanding (i : Nat) (within : i ≤ digits.length) :
      landing.ink (start+(i : Int),top) = (digits.take count)[i]?.map digitGlyph := by
    rw [beforeWrite,onlyMark _ _ (by omega)]
    simpa only [startAddress] using state.landing i within
  obtain ⟨blank,d,located,blankPos,inkD⟩ :=
    scanEast_runs landing start top dest (offset 0 0) startPos (by dsimp [dest]; omega)
      (fun u lo hi => by
        let i := (u-start).toNat
        have addr : u = start+(i : Int) := by dsimp [i]; omega
        change (landing.ink (u+0,top+0)).isSome = _
        have cell : landing.ink (u,top) = (digits.take count)[i]?.map digitGlyph := by
          exact (congrArg (fun u => landing.ink (u,top)) addr).trans (originalLanding i (by dsimp [i,dest] at *; omega))
        simp only [Int.add_zero]
        rw [cell]
        by_cases h : i < count
        · rw [List.getElem?_eq_getElem (by simp; omega)]
          simp [show u < dest by dsimp [i,dest] at *; omega]
        · rw [List.getElem?_eq_none (by simp; omega)]
          simp [show ¬ u < dest by dsimp [i,dest] at *; omega])
  have destBlank : sample blank (offset 0 0) = none := by
    change blank.ink (shift blank.pos (0,0)) = _
    rw [blankPos,show shift (dest,top) (0,0)=(dest,top) by simp [shift],inkD]
    rw [show dest=start+(count : Int) by rfl,originalLanding _ (by omega),
      List.getElem?_eq_none (by simp [Nat.min_eq_left (by omega : count ≤ digits.length)])]
    rfl
  let written := write blank (offset 0 0) (digitGlyph digit)
  have effect (u v : Int) : written.ink (u,v) =
      if (u,v) = (dest,top) then some (digitGlyph digit) else marked.ink (u,v) := by
    simp [written,write,blankPos,shift,inkD,beforeWrite]
  have newLanding (i : Nat) (within : i ≤ digits.length) :
      written.ink (start+(i : Int),top) = (digits.take (count+1))[i]?.map digitGlyph := by
    rw [effect]
    by_cases same : i = count
    · subst i
      rw [ite_eq_left rfl,List.getElem?_take,ite_eq_left (by omega),List.getElem?_eq_getElem inside]
      rfl
    · rw [ite_eq_right (by intro h; have eq := congrArg Prod.fst h; simp [dest] at eq; omega),
        onlyMark _ _ (by omega)]
      have revise : (digits.take count)[i]? = (digits.take (count+1))[i]? := by
        rw [List.getElem?_take,List.getElem?_take]
        by_cases h : i < count
        · simp [h,show i < count+1 by omega]
        · simp [h,show ¬ i < count+1 by omega]
      rw [← revise]
      simpa only [startAddress] using state.landing i within
  have newGap : written.ink (start-1,top) = none := by
    rw [effect,ite_eq_right (by intro h; have eq := congrArg Prod.fst h; change start-1=dest at eq; dsimp [dest] at eq; omega),
      onlyMark _ _ (by omega)]
    simpa only [startAddress, show head+(digits.length : Int)+5-1 = head+(digits.length : Int)+4 by omega] using state.landingGap
  obtain ⟨left,e,rewound,leftPos,inkE⟩ :=
    scanWest_runs written dest top start (offset (-1) 0) blankPos (by dsimp [dest]; omega)
      (fun u lo hi => by
        change (written.ink (u+(-1),top+0)).isSome = _
        rw [Int.add_zero]
        by_cases edge : u = start
        · subst u
          rw [show start+(-1)=start-1 by omega,newGap]
          simp
        · let i := (u-1-start).toNat
          have addr : u+(-1)=start+(i : Int) := by dsimp [i]; omega
          have bound : i < (digits.take (count+1)).length := by
            simp
            dsimp [dest] at hi
            dsimp [i]
            omega
          rw [addr,newLanding i (by simp at bound; omega),List.getElem?_eq_getElem bound]
          simp [show start < u by omega])
  obtain ⟨guideTop,f,approached,inkF,guideTopPos⟩ := walkBy_runs west 2 left
  have atTop : guideTop.pos = (guide,top) := by
    simp [guideTopPos,leftPos,start,shift]; omega
  have enteredInk := inkF.trans inkE
  have safeGuide (v : Int) (lo : bottom-1 ≤ v) (hi : v ≤ top) :
      (guideTop.ink (guide,v)).isSome = decide (bottom ≤ v ∧ v < top) := by
    rw [enteredInk,effect,ite_eq_right,← inkA,liveGuide _ lo hi]
    intro h
    have equal := congrArg Prod.fst h
    change guide = dest at equal
    dsimp [dest,start] at equal
    omega
  obtain ⟨lower,g,descended,lowerPos,inkG⟩ :=
    descendGuide_runs guideTop guide bottom top (by omega) atTop safeGuide
  have neither (u v : Int) (offMark : (u,v) ≠ (source,bottom+2)) (offDest : (u,v) ≠ (dest,top)) :
      lower.ink (u,v) = input.ink (u,v) := by
    rw [inkG,enteredInk,effect,ite_eq_right offDest,markEffect,ite_eq_right offMark]
  have keptSource := state.source.congr (fun u v same =>
    neither u v (fun h => by have eq := congrArg Prod.snd h; change v=bottom+2 at eq; omega)
      (fun h => by have eq := congrArg Prod.snd h; change v=top at eq; omega))
  have nextMarks : QuotientMarks lower head bottom digits.length (count+1) := by
    intro u lo hi
    rw [inkG,enteredInk,effect,ite_eq_right (by intro h; have eq := congrArg Prod.snd h; change bottom+2=top at eq; omega),
      markEffect]
    by_cases placed : u = source
    · subst u
      rw [ite_eq_left rfl]
      simp [source]; omega
    · rw [ite_eq_right (fun h => placed (congrArg Prod.fst h)),state.marks _ lo hi]
      have same : (head-2-(count : Int) < u ∧ u ≤ head-2) ↔
          (head-2-((count+1 : Nat) : Int) < u ∧ u ≤ head-2) := by
        dsimp [source] at placed
        omega
      simp only [same]
  obtain ⟨out,h,returned,finalPos,finalInk⟩ :=
    toQuotient_runs lower head bottom digits (count+1) (by omega) (by omega)
      keptSource nextMarks lowerPos
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 1) 1 markBlank)
    (runs_then ⟨a,departed⟩ (runs_then ⟨b,risen⟩ (runs_then ⟨c,crossed⟩
      (runs_then ⟨d,located⟩ (runs_then (stampAt_runs blank (offset 0 0) digit destBlank)
        (runs_then ⟨e,rewound⟩ (runs_then ⟨f,approached⟩ (runs_then ⟨g,descended⟩ ⟨h,returned⟩))))))))
  refine ⟨out,actions,?_,⟨finalPos,keptSource.congr (fun _ _ _ => congrFun finalInk _),
    ?_,?_,?_,?_⟩,?_⟩
  · simpa [ferryNumerator,leaveQuotient,rightEnd,leftEnd,seq,append_assoc,append_stop,append] using ran
  · intro u lo hi
    rw [finalInk]
    exact nextMarks _ lo hi
  · intro v lo hi
    rw [finalInk,inkG]
    exact safeGuide v lo hi
  · intro i within
    rw [finalInk,inkG,enteredInk]
    simpa only [startAddress] using newLanding i within
  · rw [finalInk,inkG,enteredInk]
    simpa only [startAddress, show head+(digits.length : Int)+5-1 = head+(digits.length : Int)+4 by omega] using newGap
  · intro u v outside
    rw [finalInk]
    apply neither
    · intro h
      have ⟨col,row⟩ := Prod.mk.inj h
      unfold QuotientFerryWrites at outside
      dsimp [source] at col
      omega
    · intro h
      have ⟨col,row⟩ := Prod.mk.inj h
      unfold QuotientFerryWrites at outside
      dsimp [dest,start,guide,w] at col
      omega

/-- Geometry supplied by the completed division and the untouched workspace beside it. -/
structure QuotientFerryEntry (input : Board limits) (head bottom top : Int) (digits : List Digit) : Prop where
  cursor : input.pos = (head+(digits.length : Int),bottom)
  source : QuotientSource input head bottom digits
  progress : QuotientMarks input head bottom digits.length 0
  covered : InkGcd.Covered input (head+(digits.length : Int)-1) bottom top
  topMark : (input.ink (head+(digits.length : Int)-1,top)).isSome
  upperClear : ∀ v, top < v → v ≤ top+9 → input.ink (head+(digits.length : Int)-1,v) = none
  sideClear : ∀ v, bottom-1 ≤ v → v ≤ top+5 → input.ink (head+(digits.length : Int)+3,v) = none
  probeClear : ∀ v, bottom-4 ≤ v → v ≤ top+9 → input.ink (head+(digits.length : Int)+1,v) = none
  landing : ∀ i : Nat, i ≤ digits.length → input.ink (head+(digits.length : Int)+5+(i : Int),top+5) = none
  landingGap : input.ink (head+(digits.length : Int)+4,top+5) = none

private theorem ferryQuotientAll_runs (input : Board limits) (head bottom top : Int)
    (digits : List Digit) (above : bottom+2 < top)
    (ready : QuotientFerryState input head bottom top digits 0) :
    ∃ out actions, Runs (forDigits (offset 0 0) ferryNumerator) input (out,true) actions ∧
      QuotientFerryState out head bottom top digits digits.length ∧
      ∀ u v, ¬ QuotientFerryWrites head bottom top digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let invariant (n : Nat) (board : Board limits) :=
    QuotientFerryState board head bottom top digits n ∧
      ∀ u v, ¬ QuotientFerryWrites head bottom top digits.length u v → board.ink (u,v) = input.ink (u,v)
  have visible (i : Nat) (within : i ≤ digits.length) (board : Board limits)
      (state : invariant i board) :
      sample board (offset 0 0) = digits[i]?.map digitGlyph := by
    simpa [sample,shift,state.1.cursor] using state.1.source.payload i within
  have step (i : Nat) (inside : i < digits.length) (board : Board limits) (state : invariant i board) :
      ∃ out actions, Runs (ferryNumerator digits[i]) board (out,true) actions ∧ invariant (i+1) out := by
    obtain ⟨out,actions,ran,next,frame⟩ :=
      ferryQuotientDigit_runs board head bottom top digits i inside above state.1
    exact ⟨out,actions,ran,next,fun u v outside => (frame _ _ outside).trans (state.2 _ _ outside)⟩
  obtain ⟨out,actions,ran,finish⟩ := forDigits_indexed_runs (offset 0 0) ferryNumerator
    digits invariant visible step input ⟨ready,fun _ _ _ => rfl⟩
  exact ⟨out,actions,ran,finish⟩

/-- The same charged ferry serves either quotient. -/
theorem recoverQuotient_runs (input : Board limits) (head bottom top : Int) (digits : List Digit)
    (height : bottom ≤ top) (positive : 0 < digits.length)
    (ready : QuotientFerryEntry input head bottom top digits) :
    ∃ out actions, Runs recoverQuotient input (out,true) actions ∧
      out.pos = (head+(digits.length : Int)+3,top+5) ∧
      (∀ i ≤ digits.length, out.ink (head+(digits.length : Int)+5+(i : Int),top+5) = digits[i]?.map digitGlyph) ∧
      out.ink (head+(digits.length : Int)+4,top+5) = none ∧
      (∀ v, bottom-1 ≤ v → v ≤ top+5 →
        (out.ink (head+(digits.length : Int)+3,v)).isSome = decide (bottom ≤ v ∧ v < top+5)) ∧
      ∀ u v, ¬ QuotientFerryWrites head bottom (top+5) digits.length u v →
        ¬ (u = head+(digits.length : Int)+3 ∧ bottom ≤ v ∧ v < top+5) →
        out.ink (u,v) = input.ink (u,v) := by
  let x := head+(digits.length : Int)+3
  let landing := top+5
  obtain ⟨near,a,moved,inkA,posA⟩ := walkBy_runs east 3 input
  have atMargin : near.pos = (x,bottom) := by simp [posA,ready.cursor,x,shift]
  obtain ⟨upper,b,traced,upperPos,upperInk⟩ :=
    traceNorth_from_coverage near x bottom top height atMargin
      (fun v lo hi => by rw [inkA]; exact ready.sideClear v lo hi)
      (fun v lo hi => by
        rw [inkA,show x-2=head+(digits.length : Int)+1 by dsimp [x]; omega]
        exact ready.probeClear v lo hi)
      (by rw [show x-4=head+(digits.length : Int)-1 by dsimp [x]; omega]
          exact ready.covered.keep (fun site seen => by simpa [inkA] using seen))
      (by simpa [inkA,show x-4=head+(digits.length : Int)-1 by dsimp [x]; omega] using ready.topMark)
      (fun v lo hi => by
        rw [inkA,show x-4=head+(digits.length : Int)-1 by dsimp [x]; omega]
        exact ready.upperClear v lo hi)
  have rail (v : Int) (lo : bottom-1 ≤ v) (hi : v ≤ landing) :
      (upper.ink (x,v)).isSome = decide (bottom ≤ v ∧ v < landing) := by
    rw [upperInk,inkA]
    by_cases h : bottom ≤ v ∧ v < landing
    · simp [landing,h]
    · have blank : input.ink (x,v) = none := ready.sideClear v lo hi
      simp [landing,h,blank]
  obtain ⟨foot,c,down,footPos,inkC⟩ :=
    descendGuide_runs upper x bottom landing (by dsimp [landing]; omega) upperPos rail
  have unmarked (u v : Int) (outside : ¬ (u = x ∧ bottom ≤ v ∧ v < landing)) :
      foot.ink (u,v) = input.ink (u,v) := by
    rw [inkC,upperInk,inkA,ite_eq_right outside]
  have footprint : QuotientSource foot head bottom digits := by
    refine ⟨?_,?_,?_⟩
    · intro i bound
      rw [unmarked _ _ (by dsimp [x]; omega)]
      exact ready.source.payload i bound
    · rw [unmarked _ _ (by dsimp [x]; omega)]
      exact ready.source.gap
    · intro u lo hi
      rw [unmarked _ _ (by dsimp [x]; omega)]
      exact ready.source.right u lo hi
  have noMarks : QuotientMarks foot head bottom digits.length 0 := by
    intro u lo hi
    rw [unmarked _ _ (by dsimp [x]; omega)]
    exact ready.progress u lo hi
  obtain ⟨first,d,entered,firstPos,firstInk⟩ :=
    toQuotient_runs foot head bottom digits 0 (by omega) positive footprint noMarks footPos
  have initial : QuotientFerryState first head bottom landing digits 0 := by
    refine ⟨firstPos,footprint.congr (fun _ _ _ => congrFun firstInk _),?_,?_,?_,?_⟩
    · intro u lo hi
      rw [firstInk]
      exact noMarks u lo hi
    · intro v lo hi
      rw [firstInk,inkC]
      exact rail _ lo hi
    · intro i hi
      rw [firstInk,unmarked _ _ (by dsimp [x]; omega),ready.landing i hi]
      simp
    · rw [firstInk,unmarked _ _ (by dsimp [x]; omega)]
      exact ready.landingGap
  obtain ⟨full,e,carried,finished,fullFrame⟩ :=
    ferryQuotientAll_runs first head bottom landing digits (by dsimp [landing]; omega) initial
  obtain ⟨endRail,f,departed,endPos,inkF⟩ :=
    leaveQuotient_runs full head bottom digits (head-2-(digits.length : Int)) (offset 1 1)
      (by omega) finished.cursor finished.source
      (fun u lo hi => by
        change (full.ink (u+1,bottom+1+1)).isSome = _
        rw [show bottom+1+1=bottom+2 by omega,finished.marks _ (by omega) (by omega)]
        simp [show head-2-(digits.length : Int) < u+1 by omega,show u+1 ≤ head-2 ↔ u < head-2 by omega])
  obtain ⟨out,g,ascended,outPos,inkG⟩ :=
    ascendGuide_runs endRail x bottom landing (by dsimp [landing]; omega) endPos
      (fun v lo hi => by rw [inkF,finished.guide _ (by omega) hi]; simp [lo])
  obtain ⟨actions,ran⟩ := runs_then ⟨a,moved⟩ (runs_then ⟨b,traced⟩
    (runs_then ⟨c,down⟩ (runs_then ⟨d,entered⟩ (runs_then ⟨e,carried⟩
      (runs_then ⟨f,departed⟩ ⟨g,ascended⟩)))))
  refine ⟨out,actions,?_,outPos,?_,?_,?_,?_⟩
  · simpa [recoverQuotient,leaveQuotient,seq,append_assoc,append_stop,append] using ran
  · intro i hi
    rw [inkG,inkF,finished.landing i hi,List.take_length]
  · rw [inkG,inkF]
    exact finished.landingGap
  · intro v lo hi
    rw [inkG,inkF]
    exact finished.guide v lo hi
  · intro u v noFerry noGuide
    rw [inkG,inkF,fullFrame _ _ noFerry,firstInk,unmarked _ _ noGuide]

end Grade4.InkReduction
