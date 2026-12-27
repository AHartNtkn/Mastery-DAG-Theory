import InkFractionRoutingProof

/-! Physical guide movement for copying the original denominator inputs. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionArithmetic
open Ink Ink.Preparation Ink.Procedure InkDecimal
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkBand (north east west)

structure HeaderLane where
  right : Bool
  width : Nat
  panel : Int
  separated : 10 ≤ panel

def HeaderLane.top (l : HeaderLane) : Int := origin+7*(l.width : Int)
def HeaderLane.sourceX (l : HeaderLane) : Int := if l.right then 2 else 0
def HeaderLane.sentX (l : HeaderLane) : Int := if l.right then -2 else -1
def HeaderLane.sourceY (_ : HeaderLane) (i : Nat) : Int := origin+7*(i : Int)
def HeaderLane.target (l : HeaderLane) (i : Int) : Site :=
  if l.right then (l.panel,origin+7*i) else (l.panel+2*i,origin-4)
def HeaderLane.step (l : HeaderLane) : UnitStep := if l.right then north else east
def HeaderLane.stride (l : HeaderLane) : Nat := if l.right then 7 else 2

/-- Source glyphs stay in their original lanes throughout transport. -/
structure HeaderRows (l : HeaderLane) (ds : List Digit) (used : Nat) (b : Board limits) : Prop where
  cursor : b.pos = (l.sourceX,l.sourceY used)
  width : ds.length = l.width
  source : ∀ j : Nat, read b l.sourceX (l.sourceY j) = ds[j]?.map digitGlyph
  sent : ∀ j : Nat, read b l.sentX (l.sourceY j) =
    if j < used then some (digitGlyph 1) else none
  destination : ∀ j : Int, -1 ≤ j → j < (l.width : Int) →
    b.ink (l.target j) = transportedDigit ds used j
  vertical : ∀ v : Int, 19 ≤ v → v ≤ l.top →
    (read b (-10) v == some (18 : Glyph limits)) = decide (20 ≤ v)
  floor : ∀ x : Int, -11 ≤ x → x ≤ l.panel+1 →
    (read b x 20).isSome = decide (-10 ≤ x ∧ x ≤ l.panel)
  side : ∀ v : Int, origin-1 ≤ v → v ≤ l.top →
    (read b (l.panel-3) v).isSome = decide (origin ≤ v)

theorem descendHeader (l : HeaderLane) (b : Board limits) (z : Int)
    (below : z ≤ l.top) (above : origin ≤ z)
    (rail : ∀ v : Int, 19 ≤ v → v ≤ l.top →
      (read b (-10) v == some (18 : Glyph limits)) = decide (20 ≤ v)) :
    ∃ actions, Runs descendToFloor (atSite b (-10,z)) (atSite b (-10,20),true) actions := by
  apply sweep_at b _ _ (.isGlyph (offset 0 (-1)) 18) south 1 (z-20).toNat
  · simp [offsetAfter,shift]; change 30 ≤ z at above; omega
  · intro i le
    let v := z-(i : Int)-1
    have addr : shift (offsetAfter (-10,z) south 1 i) (offset 0 (-1)).val = (-10,v) := by
      simp [offsetAfter,shift,v,Int.sub_eq_add_neg,Int.add_assoc]
    simp only [sees,sample,atSite]
    rw [addr]
    change (read b (-10) v == some _) = _
    change 30 ≤ z at above
    rw [rail _ (by dsimp [v]; omega) (by dsimp [v]; omega)]
    congr 1
    apply propext
    dsimp [v]
    omega

private theorem floorSweep (l : HeaderLane) (b : Board limits) (backward : Bool)
    (rail : ∀ x : Int, -11 ≤ x → x ≤ l.panel+1 →
      (read b x 20).isSome = decide (-10 ≤ x ∧ x ≤ l.panel)) :
    ∃ actions, Runs (if backward then leavePanel else reachPanel)
      (atSite b ((if backward then l.panel else -10),20))
      (atSite b ((if backward then -10 else l.panel),20),true) actions := by
  let direction := if backward then west else east
  let port : Offset limits := if backward then offset (-1) 0 else offset 1 0
  let start : Int := if backward then l.panel else -10
  let finish : Int := if backward then -10 else l.panel
  have shape : (if backward then leavePanel else reachPanel) = scan port direction := by
    cases backward <;> rfl
  rw [shape]
  change ∃ actions, Runs (scan port direction) (atSite b (start,20)) (atSite b (finish,20),true) actions
  have panel := l.separated
  apply sweep_at b _ _ (.occupied port) direction 1 (l.panel+10).toNat
  · cases backward <;> simp [start,finish,direction,offsetAfter,shift] <;> omega
  · intro i le
    let x : Int := if backward then l.panel-i-1 else -9+i
    have addr : shift (offsetAfter (start,20) direction 1 i) port.val = (x,20) := by
      cases backward <;> simp [start,direction,port,offsetAfter,shift,x,Int.sub_eq_add_neg,Int.add_assoc] <;> omega
    simp only [sees,sample,atSite]
    rw [addr]
    change (read b x 20).isSome = _
    have lo : -11 ≤ x := by cases backward <;> simp [x] <;> omega
    have hi : x ≤ l.panel+1 := by cases backward <;> simp [x] <;> omega
    rw [rail _ lo hi]
    congr 1
    apply propext
    cases backward <;> simp [x] <;> omega

private theorem enterTarget (l : HeaderLane) (b : Board limits) (used : Nat)
    (inside : used < l.width) (ds : List Digit) (width : ds.length = l.width)
    (row : ∀ j : Int, -1 ≤ j → j < (l.width : Int) →
      b.ink (l.target j) = transportedDigit ds used j) :
    ∃ actions, Runs (.sweep (.occupied (offset 0 0)) (walkBy l.step l.stride) .stop)
      (atSite b (l.target 0)) (atSite b (l.target used),true) actions := by
  apply sweep_at b _ _ (.occupied (offset 0 0)) l.step l.stride used
  · cases h : l.right <;>
      simp [HeaderLane.step,HeaderLane.stride,HeaderLane.target,offsetAfter,shift,h,Int.mul_comm]
  · intro i within
    have addr : shift (offsetAfter (l.target 0) l.step l.stride i) (offset 0 0).val = l.target i := by
      cases h : l.right <;>
        simp [HeaderLane.step,HeaderLane.stride,HeaderLane.target,offsetAfter,shift,h,Int.mul_comm]
    simp only [sees,sample,atSite]
    rw [addr,row _ (by omega) (by omega)]
    by_cases existsDigit : i < used
    · have bound : i < ds.length := by omega
      simp [transportedDigit,inputDigit,existsDigit,List.getElem?_eq_getElem bound]
    · simp [transportedDigit,existsDigit]

private theorem rewindLeft (l : HeaderLane) (b : Board limits) (used : Nat)
    (left : l.right = false) (inside : used ≤ l.width) (ds : List Digit) (width : ds.length = l.width)
    (row : ∀ j : Int, -1 ≤ j → j < (used : Int) → b.ink (l.target j) = inputDigit ds j) :
    ∃ actions, Runs (.sweep (.occupied (offset (-2) 0)) (walkBy west 2) .stop)
      (atSite b (l.target used)) (atSite b (l.target 0),true) actions := by
  apply sweep_at b _ _ (.occupied (offset (-2) 0)) west 2 used
  · simp [HeaderLane.target,left,offsetAfter,shift]; omega
  · intro i within
    let j : Int := (used : Int)-i-1
    have addr : shift (offsetAfter (l.target used) west 2 i) (offset (-2) 0).val = l.target j := by
      simp [HeaderLane.target,left,offsetAfter,shift,j,Int.sub_eq_add_neg,Int.add_assoc] <;> omega
    simp only [sees,sample,atSite]
    rw [addr,row _ (by dsimp [j]; omega) (by dsimp [j]; omega)]
    by_cases existsDigit : i < used
    · have before : 0 ≤ j := by dsimp [j]; omega
      have bound : j.toNat < ds.length := by dsimp [j]; omega
      simp [inputDigit,before,existsDigit,List.getElem?_eq_getElem bound]
    · have after : ¬ 0 ≤ j := by dsimp [j]; omega
      simp [inputDigit,after,existsDigit]

private theorem rewindSide (l : HeaderLane) (b : Board limits) (used : Nat)
    (inside : used ≤ l.width)
    (side : ∀ v : Int, origin-1 ≤ v → v ≤ l.top →
      (read b (l.panel-3) v).isSome = decide (origin ≤ v)) :
    ∃ actions, Runs (scan (offset 0 (-1)) south)
      (atSite b (l.panel-3,l.sourceY used)) (atSite b (l.panel-3,origin),true) actions := by
  apply sweep_at b _ _ (.occupied (offset 0 (-1))) south 1 (7*used)
  · simp [offsetAfter,shift,HeaderLane.sourceY]; omega
  · intro i within
    let v := l.sourceY used-i-1
    have addr : shift (offsetAfter (l.panel-3,l.sourceY used) south 1 i) (offset 0 (-1)).val =
        (l.panel-3,v) := by simp [offsetAfter,shift,v,Int.sub_eq_add_neg,Int.add_assoc]
    simp only [sees,sample,atSite]
    rw [addr]
    change (read b (l.panel-3) v).isSome = _
    rw [side _ (by dsimp [v,HeaderLane.sourceY]; omega) (by dsimp [v,HeaderLane.top,HeaderLane.sourceY]; omega)]
    congr 1
    apply propext
    dsimp [v,HeaderLane.sourceY]
    omega

private theorem sentHeader (l : HeaderLane) (b : Board limits) (used : Nat)
    (sent : ∀ j : Nat, read b l.sentX (l.sourceY j) =
      if j < used then some (digitGlyph 1) else none) :
    ∃ actions, Runs
      (.sweep (.occupied (if l.right then offset (-4) 0 else offset (-1) 0)) (walkBy north 7) .stop)
      (atSite b (l.sourceX,origin)) (atSite b (l.sourceX,l.sourceY used),true) actions := by
  let port : Offset limits := if l.right then offset (-4) 0 else offset (-1) 0
  apply sweep_at b _ _ (.occupied port) north 7 used
  · simp [offsetAfter,shift,HeaderLane.sourceY,Int.mul_comm]
  · intro i within
    have addr : shift (offsetAfter (l.sourceX,origin) north 7 i) port.val = (l.sentX,l.sourceY i) := by
      cases right : l.right <;> simp [port,offsetAfter,shift,HeaderLane.sourceX,HeaderLane.sourceY,
        HeaderLane.sentX,right,Int.mul_comm]
    simp only [sees,sample,atSite]
    rw [addr]
    change (read b l.sentX (l.sourceY i)).isSome = _
    rw [sent]
    by_cases earlier : i < used <;> simp [earlier]

/-- One selected raw denominator digit makes the physical trip to the other
panel, including return to the next unsent digit. -/
theorem rawDenominator_runs {l ds used b d} (ready : HeaderRows l ds used b)
    (selected : ds[used]? = some d) :
    ∃ out actions, Runs (rawDenominator l.right d) b (out,true) actions ∧
      HeaderRows l ds (used+1) out ∧
      (∀ site, site ≠ (l.sentX,l.sourceY used) → site ≠ l.target used → out.ink site = b.ink site) := by
  let source : Site := (l.sentX,l.sourceY used)
  let target := l.target used
  let marked := inkAt b source (digitGlyph 1)
  let loaded := inkAt marked target (digitGlyph d)
  let out := atSite loaded (l.sourceX,l.sourceY (used+1))
  have bound := List.getElem?_eq_some_iff.mp selected |>.1
  have inside : used < l.width := by rw [← ready.width]; exact bound
  have panel := l.separated
  have sourceX : -2 ≤ l.sentX ∧ l.sentX ≤ -1 := by
    cases h : l.right <;> simp [HeaderLane.sentX,h]
  have targetX : l.panel ≤ target.1 := by
    cases h : l.right <;> simp [target,HeaderLane.target,h] <;> omega
  have targetY : 20 < target.2 := by
    cases h : l.right <;> simp [target,HeaderLane.target,h,origin] <;> omega
  have sourceY : 20 < source.2 := by simp [source,HeaderLane.sourceY,origin] <;> omega
  have sameMarked (x y : Int) (away : (x,y) ≠ source) : read marked x y = read b x y := by
    change (if (x,y) = source then some (digitGlyph 1) else read b x y) = _
    exact ite_eq_right away
  have sameLoaded (x y : Int) (src : (x,y) ≠ source) (dst : (x,y) ≠ target) :
      read loaded x y = read b x y := by
    change (if (x,y) = target then some (digitGlyph d) else read marked x y) = _
    rw [ite_eq_right dst,sameMarked _ _ src]
  have notSource (x y : Int) (different : x ≠ l.sentX) : (x,y) ≠ source :=
    fun eq => different (congrArg Prod.fst eq)
  have notTarget (x y : Int) (different : x < l.panel) : (x,y) ≠ target :=
    fun eq => by have atX := congrArg Prod.fst eq; change x = target.1 at atX; omega
  have markedRail (v : Int) (lo : 19 ≤ v) (hi : v ≤ l.top) :
      (read marked (-10) v == some (18 : Glyph limits)) = decide (20 ≤ v) := by
    rw [sameMarked _ _ (notSource _ _ (by omega)),ready.vertical _ lo hi]
  have markedFloor (x : Int) (lo : -11 ≤ x) (hi : x ≤ l.panel+1) :
      (read marked x 20).isSome = decide (-10 ≤ x ∧ x ≤ l.panel) := by
    rw [sameMarked _ _ (fun eq => by have h := congrArg Prod.snd eq; change 20 = source.2 at h; omega),
      ready.floor _ lo hi]
  have loadedFloor (x : Int) (lo : -11 ≤ x) (hi : x ≤ l.panel+1) :
      (read loaded x 20).isSome = decide (-10 ≤ x ∧ x ≤ l.panel) := by
    rw [sameLoaded _ _ (fun eq => by have h := congrArg Prod.snd eq; change 20 = source.2 at h; omega)
      (fun eq => by have h := congrArg Prod.snd eq; change 20 = target.2 at h; omega),ready.floor _ lo hi]
  have loadedSide (v : Int) (lo : origin-1 ≤ v) (hi : v ≤ l.top) :
      (read loaded (l.panel-3) v).isSome = decide (origin ≤ v) := by
    rw [sameLoaded _ _ (notSource _ _ (by omega)) (notTarget _ _ (by omega)),ready.side _ lo hi]
  have markedDestination (j : Int) (lo : -1 ≤ j) (hi : j < (l.width : Int)) :
      marked.ink (l.target j) = transportedDigit ds used j := by
    have separated : (l.target j).1 ≠ l.sentX := by
      cases h : l.right <;> simp [HeaderLane.target,h] <;> omega
    exact (sameMarked _ _ (notSource _ _ separated)).trans (ready.destination _ lo hi)
  have targetInjective : Function.Injective l.target := by
    intro x y eq
    cases h : l.right
    · have p := congrArg Prod.fst eq
      simp [HeaderLane.target,h] at p
      omega
    · have p := congrArg Prod.snd eq
      simp [HeaderLane.target,h] at p
      omega
  have loadedDestination (j : Int) (lo : -1 ≤ j) (hi : j < (l.width : Int)) :
      loaded.ink (l.target j) = transportedDigit ds (used+1) j := by
    change (if l.target j = target then some (digitGlyph d) else marked.ink (l.target j)) = _
    by_cases same : j = (used : Int)
    · subst j
      simp [target,transportedDigit,inputDigit,selected] <;> omega
    · rw [ite_eq_right (fun eq => same (targetInjective eq)),markedDestination _ lo hi]
      have iff : j < (used : Int) ↔ j < (↑(used+1) : Int) := by omega
      simp only [transportedDigit,iff]
  have loadedSent (j : Nat) :
      read loaded l.sentX (l.sourceY j) = if j < used+1 then some (digitGlyph 1) else none := by
    rw [read_inkAt,ite_eq_right (notTarget _ _ (by omega)),read_inkAt]
    by_cases same : j = used
    · subst j
      simp [source]
    · have dif : (l.sentX,l.sourceY j) ≠ source := by
        intro eq
        have y := congrArg Prod.snd eq
        simp [source,HeaderLane.sourceY] at y
        omega
      rw [ite_eq_right dif,ready.sent]
      by_cases earlier : j < used
      · simp [earlier,show j < used+1 by omega]
      · simp [earlier,show ¬ j < used+1 by omega]
  have bPos : atSite b (l.sourceX,l.sourceY used) = b :=
    Board.mk.injEq .. |>.mpr ⟨rfl,ready.cursor.symm⟩
  suffices ran : ∃ actions, Runs (rawDenominator l.right d) b (out,true) actions by
    obtain ⟨actions,ran⟩ := ran
    refine ⟨out,actions,ran,⟨rfl,ready.width,?_,loadedSent,loadedDestination,?_,loadedFloor,loadedSide⟩,?_⟩
    · intro j
      have bounds : 0 ≤ l.sourceX ∧ l.sourceX ≤ 2 := by
        cases h : l.right <;> simp [HeaderLane.sourceX,h]
      exact (sameLoaded _ _ (notSource _ _ (by omega)) (notTarget _ _ (by omega))).trans (ready.source j)
    · intro v lo hi
      change (read loaded (-10) v == some (18 : Glyph limits)) = _
      rw [sameLoaded _ _ (notSource _ _ (by omega)) (notTarget _ _ (by omega)),ready.vertical _ lo hi]
    · intro site src dst
      simp [out,atSite,loaded,marked,inkAt,src,dst,source,target]
  let port : Offset limits := if l.right then offset (-4) 0 else offset (-1) 0
  have addr : shift (l.sourceX,l.sourceY used) port.val = source := by
    cases h : l.right <;> simp [port,h,source,shift,HeaderLane.sourceX,HeaderLane.sentX]
  have fresh : b.ink source = none := by
    change read b l.sentX (l.sourceY used) = _
    simp [ready.sent]
  have descend := descendHeader l marked (l.sourceY used)
    (by unfold HeaderLane.sourceY HeaderLane.top; omega) (by unfold HeaderLane.sourceY; omega) markedRail
  have reach := floorSweep l marked false markedFloor
  have leave := floorSweep l loaded true loadedFloor
  have dispatch := sentHeader l loaded (used+1) loadedSent
  have stampedTarget : marked.ink (l.target used) = none := by
    rw [markedDestination _ (by omega) (by omega)]
    simp [transportedDigit]
  have markDigit : ∃ actions, Runs (InkReduction.stampAt (offset 0 0) d)
      (atSite marked (l.target used)) (atSite loaded (l.target used),true) actions := by
    simpa [shift,target,loaded] using stamp_at marked (l.target used) (offset 0 0) d
      (by simpa [shift] using stampedTarget)
  unfold rawDenominator
  apply seq_cons_runs
  · rw [← bPos]
    simpa [addr] using stamp_at b (l.sourceX,l.sourceY used) port 1 (addr.symm ▸ fresh)
  apply seq_cons_runs (show ∃ acts,
      Runs (walkBy west (10+(if l.right then 2 else 0))) (atSite marked (l.sourceX,l.sourceY used))
        (atSite marked (-10,l.sourceY used),true) acts by
    cases h : l.right <;> apply walk_at <;> simp [HeaderLane.sourceX,h,offsetAfter,shift])
  apply seq_cons_runs descend
  apply seq_cons_runs reach
  apply seq_cons_runs (m := atSite loaded (l.panel,20))
  · cases h : l.right
    · simp only [Bool.false_eq_true,ite_false]
      apply seq_cons_runs (show ∃ actions, Runs (walkBy north 6) (atSite marked (l.panel,20))
        (atSite marked (l.target 0),true) actions by
          apply walk_at
          simp [HeaderLane.target,h,origin,offsetAfter,shift])
      apply seq_cons_runs (show ∃ actions, Runs (.sweep (.occupied (offset 0 0)) (walkBy east 2) .stop)
          (atSite marked (l.target 0)) (atSite marked (l.target used),true) actions by
        simpa [HeaderLane.step,HeaderLane.stride,h] using
          enterTarget l marked used inside ds ready.width markedDestination)
      apply seq_cons_runs markDigit
      apply seq_cons_runs (rewindLeft l loaded used h (by omega) ds ready.width (fun j lo hi => by
        rw [loadedDestination _ lo (by omega)]
        simp [transportedDigit,show j < (used : Int)+1 by omega]))
      apply seq_cons_runs (walk_at loaded (l.target 0) (l.panel,20) south 6 (by
        simp [HeaderLane.target,h,origin,offsetAfter,shift]))
      exact ⟨[],⟨1,[],rfl⟩⟩
    · simp only [ite_true]
      apply seq_cons_runs (show ∃ actions, Runs (walkBy north 10) (atSite marked (l.panel,20))
        (atSite marked (l.target 0),true) actions by
          apply walk_at
          simp [HeaderLane.target,h,origin,offsetAfter,shift])
      apply seq_cons_runs (show ∃ actions, Runs (.sweep (.occupied (offset 0 0)) (walkBy north 7) .stop)
          (atSite marked (l.target 0)) (atSite marked (l.target used),true) actions by
        simpa [HeaderLane.step,HeaderLane.stride,h] using
          enterTarget l marked used inside ds ready.width markedDestination)
      apply seq_cons_runs markDigit
      apply seq_cons_runs (walk_at loaded (l.target used) (l.panel-3,l.sourceY used) west 3 (by
        simp [HeaderLane.target,HeaderLane.sourceY,h,offsetAfter,shift,Int.sub_eq_add_neg]))
      apply seq_cons_runs (rewindSide l loaded used (by omega) loadedSide)
      apply seq_cons_runs (walk_at loaded (l.panel-3,origin) (l.panel-3,20) south 10 (by simp [offsetAfter,shift,origin]))
      apply seq_cons_runs (walk_at loaded (l.panel-3,20) (l.panel,20) east 3 (by simp [offsetAfter,shift]))
      exact ⟨[],⟨1,[],rfl⟩⟩
  apply seq_cons_runs leave
  apply seq_cons_runs (walk_at loaded (-10,20) (-10,origin) north 10 (by simp [offsetAfter,shift,origin]))
  apply seq_cons_runs (show ∃ acts,
      Runs (walkBy east (10+(if l.right then 2 else 0))) (atSite loaded (-10,origin))
        (atSite loaded (l.sourceX,origin),true) acts by
    cases h : l.right <;> apply walk_at <;> simp [HeaderLane.sourceX,h,offsetAfter,shift])
  apply seq_cons_runs dispatch
  exact ⟨[],⟨1,[],rfl⟩⟩

/-- The actual dispatcher copies every original header glyph to its panel row. -/
theorem rawDenominator_row_runs {l ds b} (ready : HeaderRows l ds 0 b) :
    ∃ out actions,
      Runs (InkReduction.forDigits (offset 0 0) (rawDenominator l.right)) b (out,true) actions ∧
      HeaderRows l ds ds.length out ∧
      (∀ site : Site, (∀ j : Nat, site ≠ (l.sentX,l.sourceY j)) →
        (∀ j : Nat, j < ds.length → site ≠ l.target j) → out.ink site = b.ink site) := by
  let frame (out : Board limits) := ∀ site : Site, (∀ j : Nat, site ≠ (l.sentX,l.sourceY j)) →
    (∀ j : Nat, j < ds.length → site ≠ l.target j) → out.ink site = b.ink site
  let invariant (rest : List Digit) (out : Board limits) :=
    ∃ count, count ≤ ds.length ∧ rest = ds.drop count ∧ HeaderRows l ds count out ∧ frame out
  have visible (rest) (out) (valid : invariant rest out) :
      sample out (offset 0 0) = rest.head?.map digitGlyph := by
    obtain ⟨count,_,rfl,rows,_⟩ := valid
    simpa [sample,shift,rows.cursor,InkDecimal.read,List.head?_eq_getElem?,List.getElem?_drop]
      using rows.source count
  have step (d rest out) (valid : invariant (d :: rest) out) :
      ∃ mid actions, Runs (rawDenominator l.right d) out (mid,true) actions ∧ invariant rest mid := by
    obtain ⟨count,within,remaining,rows,oldFrame⟩ := valid
    have digit : ds[count]? = some d := by
      have seen := congrArg List.head? remaining
      simpa [List.head?_eq_getElem?,List.getElem?_drop] using seen.symm
    have inside := List.getElem?_eq_some_iff.mp digit |>.1
    have tail : rest = ds.drop (count+1) := by
      have changeTail := congrArg (List.drop 1) remaining
      simpa [List.drop_drop] using changeTail
    obtain ⟨mid,acts,ran,copied,unchanged⟩ := rawDenominator_runs rows digit
    exact ⟨mid,acts,ran,count+1,by omega,tail,copied,fun site src dst =>
      (unchanged site (src count) (dst count inside)).trans (oldFrame site src dst)⟩
  obtain ⟨out,acts,ran,count,within,done,rows,same⟩ :=
    InkReduction.forDigits_runs (offset 0 0) (rawDenominator l.right) invariant visible step ds b
      ⟨0,by omega,by simp,ready,fun _ _ _ => rfl⟩
  have finished : count = ds.length := by
    have length := congrArg List.length done
    simp at length
    omega
  exact ⟨out,acts,ran,finished ▸ rows,same⟩

/-- Both denominator lanes are loaded in the same run. The only changes are
the two delivered lanes and the sent marks beside their raw inputs. -/
theorem enterDenominatorPanel_runs {n : Nat} {p : Int} (panel : 10 ≤ p)
    {left right : List Digit} {b : Board limits}
    (leftReady : HeaderRows ⟨false,n,p,panel⟩ left 0 b)
    (rightReady : HeaderRows ⟨true,n,p,panel⟩ right 0 (atSite b (2,origin))) :
    let L : HeaderLane := ⟨false,n,p,panel⟩
    let R : HeaderLane := ⟨true,n,p,panel⟩
    ∃ out actions, Runs enterDenominatorPanel b (out,true) actions ∧ out.pos = (p,origin) ∧
      (∀ j : Nat, j < n → out.ink (L.target j) = left[j]?.map digitGlyph) ∧
      (∀ j : Nat, j < n → out.ink (R.target j) = right[j]?.map digitGlyph) ∧
      (∀ site : Site, (∀ j : Nat, site ≠ (L.sentX,L.sourceY j)) → (∀ j : Nat, j < n → site ≠ L.target j) →
        (∀ j : Nat, site ≠ (R.sentX,R.sourceY j)) → (∀ j : Nat, j < n → site ≠ R.target j) →
        out.ink site = b.ink site) := by
  dsimp only
  let L : HeaderLane := ⟨false,n,p,panel⟩
  let R : HeaderLane := ⟨true,n,p,panel⟩
  obtain ⟨middle,first,leftRun,ldone,lframe⟩ := rawDenominator_row_runs leftReady
  let next := atSite middle (2,origin)
  have same (x y : Int) (src : x ≠ -1) (dst : y ≠ origin-4) :
      read next x y = read b x y := by
    exact lframe (x,y)
      (fun j eq => src (congrArg Prod.fst eq))
      (fun j _ eq => dst (congrArg Prod.snd eq))
  have rightStart : HeaderRows R right 0 next := by
    refine ⟨rfl,rightReady.width,?_,?_,?_,?_,?_,?_⟩
    · intro j
      change read next 2 (R.sourceY j) = _
      rw [same _ _ (by decide) (by unfold HeaderLane.sourceY; omega)]
      exact rightReady.source j
    · intro j
      change read next (-2) (R.sourceY j) = _
      rw [same _ _ (by decide) (by unfold HeaderLane.sourceY; omega)]
      exact rightReady.sent j
    · intro j lo hi
      change read next p (origin+7*j) = _
      have safe : origin+7*j ≠ origin-4 := by omega
      rw [same _ _ (by omega) safe]
      exact rightReady.destination j lo hi
    · intro v lo hi
      change (read next (-10) v == some (18 : Glyph limits)) = _
      have verticalSame := lframe (-10,v)
        (fun j eq => by have x := congrArg Prod.fst eq; change (-10 : Int) = -1 at x; omega)
        (fun j _ eq => by have x := congrArg Prod.fst eq; change -10 = p+2*(j : Int) at x; omega)
      change read next (-10) v = read b (-10) v at verticalSame
      rw [verticalSame]
      exact rightReady.vertical v lo hi
    · intro x lo hi
      have floorSame := lframe (x,20)
        (fun j eq => by have y := congrArg Prod.snd eq; change 20 = origin+7*(j : Int) at y; change 20 = 30+7*(j : Int) at y; omega)
        (fun j _ eq => by have y := congrArg Prod.snd eq; change (20 : Int) = 26 at y; omega)
      change read next x 20 = read b x 20 at floorSame
      change (read next x 20).isSome = _
      rw [floorSame]
      exact rightReady.floor x lo hi
    · intro v lo hi
      change (read next (p-3) v).isSome = _
      rw [same _ _ (by omega) (by change 29 ≤ v at lo; change v ≠ 26; omega)]
      exact rightReady.side v lo hi
  obtain ⟨endSide,second,rightRun,rdone,rframe⟩ := rawDenominator_row_runs rightStart
  let out := atSite endSide (p,origin)
  have lPosition : atSite middle (0,L.sourceY left.length) = middle :=
    Board.mk.injEq .. |>.mpr ⟨rfl,ldone.cursor.symm⟩
  have rPosition : atSite endSide (2,R.sourceY right.length) = endSide :=
    Board.mk.injEq .. |>.mpr ⟨rfl,rdone.cursor.symm⟩
  suffices ran : ∃ actions, Runs enterDenominatorPanel b (out,true) actions by
    obtain ⟨actions,ran⟩ := ran
    refine ⟨out,actions,ran,rfl,?_,?_,?_⟩
    · intro j inside
      have old := ldone.destination j (by omega) (by change (j : Int) < (n : Int); omega)
      have untouched : endSide.ink (L.target j) = middle.ink (L.target j) :=
        rframe (L.target j)
          (fun k eq => by have y := congrArg Prod.snd eq; change origin-4 = origin+7*(k : Int) at y; omega)
          (fun k _ eq => by have y := congrArg Prod.snd eq; change origin-4 = origin+7*(k : Int) at y; omega)
      change endSide.ink (L.target j) = _
      rw [untouched,old]
      simp [transportedDigit,inputDigit,show (j : Int) < (left.length : Int) by have length : left.length = n := leftReady.width; rw [length]; exact_mod_cast inside]
    · intro j inside
      change endSide.ink (R.target j) = _
      rw [rdone.destination j (by omega) (by change (j : Int) < (n : Int); omega)]
      simp [transportedDigit,inputDigit,show (j : Int) < (right.length : Int) by have length : right.length = n := rightReady.width; rw [length]; exact_mod_cast inside]
    · intro site ls lt rs rt
      have lenL : left.length = n := leftReady.width
      have lenR : right.length = n := rightReady.width
      exact (rframe site rs (by simpa [lenR] using rt)).trans (lframe site ls (by simpa [lenL] using lt))
  unfold enterDenominatorPanel
  apply seq_cons_runs ⟨first,leftRun⟩
  apply seq_cons_runs
  · rw [← lPosition]
    exact walk_at middle (0,L.sourceY left.length) (-10,L.sourceY left.length) west 10
      (by simp [offsetAfter,shift])
  apply seq_cons_runs (descendHeader L middle _ (by unfold HeaderLane.sourceY HeaderLane.top; have length : left.length = n := leftReady.width; rw [length]; exact Int.le_refl _)
    (by unfold HeaderLane.sourceY; omega) ldone.vertical)
  apply seq_cons_runs (walk_at middle (-10,20) (-10,origin) north 10 (by simp [origin,offsetAfter,shift]))
  apply seq_cons_runs (walk_at middle (-10,origin) (2,origin) east 12 (by simp [offsetAfter,shift]))
  apply seq_cons_runs ⟨second,rightRun⟩
  apply seq_cons_runs
  · rw [← rPosition]
    exact walk_at endSide (2,R.sourceY right.length) (-10,R.sourceY right.length) west 12
      (by simp [offsetAfter,shift])
  apply seq_cons_runs (descendHeader R endSide _ (by unfold HeaderLane.sourceY HeaderLane.top; have length : right.length = n := rightReady.width; rw [length]; exact Int.le_refl _)
    (by unfold HeaderLane.sourceY; omega) rdone.vertical)
  apply seq_cons_runs (floorSweep R endSide false rdone.floor)
  apply seq_cons_runs (walk_at endSide (p,20) (p,origin) north 10 (by simp [origin,offsetAfter,shift]))
  exact ⟨[],⟨1,[],rfl⟩⟩

end Grade4.InkFractionArithmetic
