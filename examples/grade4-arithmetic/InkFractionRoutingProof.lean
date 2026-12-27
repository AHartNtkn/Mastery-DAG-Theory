import InkFractionRouting
import InkReductionDispatch

/-! Proofs for physical guide travel and authenticated digit transport. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionArithmetic
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south walkBy_runs)
open InkGcd (seq scan)

def offsetAfter (start : Site) (step : UnitStep) (distance count : Nat) : Site :=
  shift start ((count : Int)*distance*step.val.1, (count : Int)*distance*step.val.2)

/-- One circuit can step by several unit moves between successive visible marks.
The guide tests only determine where to stop; each unit move is still charged. -/
theorem walkSweep_runs (sensor : Sensor limits) (step : UnitStep) (stride count : Nat)
    (board : Board limits)
    (guide : ∀ i ≤ count,
      sees {board with pos := offsetAfter board.pos step stride i} sensor = decide (i < count)) :
    ∃ out actions, Runs (.sweep sensor (walkBy step stride) .stop) board (out,true) actions ∧
      out.ink = board.ink ∧ out.pos = offsetAfter board.pos step stride count := by
  let inv (i : Nat) (b : Board limits) :=
    b.ink = board.ink ∧ b.pos = offsetAfter board.pos step stride i
  have stateAt (i : Nat) (b : Board limits) (state : inv i b) :
      b = {board with pos := offsetAfter board.pos step stride i} :=
    Board.mk.injEq .. |>.mpr state
  have stepProof (i : Nat) (inside : i < count) (b : Board limits) (state : inv i b) :
      sees b sensor = true ∧ ∃ out actions,
        Runs (walkBy step stride) b (out,true) actions ∧ inv (i+1) out := by
    obtain ⟨out,acts,ran,ink,pos⟩ := walkBy_runs step stride b
    refine ⟨by rw [stateAt i b state, guide i (by omega)]; simp [inside],
      out,acts,ran,ink.trans state.1,?_⟩
    rw [pos,state.2]
    simp [offsetAfter,shift,Int.add_mul,Int.add_assoc,Int.mul_assoc]
  have halt (b : Board limits) (state : inv count b) : sees b sensor = false := by
    rw [stateAt count b state, guide count (Nat.le_refl _)]
    simp
  exact sweep_runs sensor (walkBy step stride) inv count stepProof halt board
    ⟨rfl,by simp [offsetAfter,shift]⟩

/-- A stamped digit is one actual local lookup, with an explicit blank target. -/
theorem stamp_runs (board : Board limits) (target : Offset limits) (digit : Digit)
    (fresh : sample board target = none) :
    ∃ actions, Runs (InkReduction.stampAt target digit) board
      (write board target (digitGlyph digit),true) actions := by
  have result : fill ⟨target, [], by simp, by simp, by decide, [(digitGlyph digit,[])],
      by decide +revert, by simp⟩ board = some (write board target (digitGlyph digit)) := by
    simp [fill, fresh, guard, bind, Option.bind, pure, unanimous, write]
  exact ⟨_, standalone_lookup_runs result⟩

structure FerryLane where
  upper : Bool
  numerator : Bool
  top : Int
  panel : Int
  topBound : 10 ≤ top
  panelBound : 0 ≤ panel

def FerryLane.stride (l : FerryLane) : Nat := if l.upper then 4 else 2
def FerryLane.base (l : FerryLane) : Int := if l.upper then 0 else l.panel
def FerryLane.sourceY (l : FerryLane) : Int := l.top + (if l.upper then 3 else -3)
def FerryLane.targetY (l : FerryLane) : Int := if l.numerator then -2 else 0
def FerryLane.sourceX (l : FerryLane) (i : Int) : Int := l.base + l.stride * i

def inputDigit (ds : List Digit) (i : Int) : Option (Glyph limits) :=
  if 0 ≤ i then ds[i.toNat]?.map digitGlyph else none

def transportedDigit (ds : List Digit) (count : Nat) (i : Int) : Option (Glyph limits) :=
  if i < (count : Int) then inputDigit ds i else none

/-- The source remains in place. Marks beside it record the delivered prefix. -/
structure FerryRows (l : FerryLane) (ds : List Digit) (count : Nat) (b : Board limits) : Prop where
  cursor : b.pos = (l.sourceX count,l.top)
  source : ∀ j : Int, -1 ≤ j → read b (l.sourceX j) l.sourceY = inputDigit ds j
  sent : ∀ j : Nat, read b (l.sourceX j+1) l.sourceY =
    if j < count then some (digitGlyph 1) else none
  destination : ∀ j : Int, read b j l.targetY = transportedDigit ds count j
  horizontal : ∀ u : Int, -11 ≤ u → u ≤ l.panel+1 →
    read b u (l.top+4) =
      if -10 ≤ u ∧ u ≤ l.panel then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none
  vertical : ∀ v : Int, 4 ≤ v → v ≤ l.top+1 →
    (read b (-10) v).isSome = decide (5 ≤ v ∧ v ≤ l.top)

def atSite (b : Board limits) (p : Site) : Board limits := {b with pos := p}

private theorem walk_to (b : Board limits) (step : UnitStep) (count : Nat) :
    ∃ actions, Runs (walkBy step count) b
      (atSite b (offsetAfter b.pos step 1 count),true) actions := by
  obtain ⟨out,actions,ran,ink,pos⟩ := walkBy_runs step count b
  have eq : out = atSite b (offsetAfter b.pos step 1 count) := by
    cases out
    exact Board.mk.injEq .. |>.mpr ⟨ink,by simpa [offsetAfter] using pos⟩
  exact ⟨actions,eq ▸ ran⟩

private theorem sweep_to (b : Board limits) (sensor : Sensor limits) (step : UnitStep)
    (stride count : Nat)
    (guide : ∀ i ≤ count, sees (atSite b (offsetAfter b.pos step stride i)) sensor =
      decide (i < count)) :
    ∃ actions, Runs (.sweep sensor (walkBy step stride) .stop) b
      (atSite b (offsetAfter b.pos step stride count),true) actions := by
  obtain ⟨out,actions,ran,ink,pos⟩ := walkSweep_runs sensor step stride count b guide
  have eq : out = atSite b (offsetAfter b.pos step stride count) := by
    cases out
    exact Board.mk.injEq .. |>.mpr ⟨ink,pos⟩
  exact ⟨actions,eq ▸ ran⟩

theorem FerryRows.visible {l ds count b} (valid : FerryRows l ds count b) :
    sample b (if l.upper then offset 0 3 else offset 0 (-3)) = ds[count]?.map digitGlyph := by
  have seen := valid.source count (by omega)
  cases h : l.upper <;>
    simpa [h,sample,shift,valid.cursor,FerryLane.sourceY,InkDecimal.read,inputDigit] using seen

theorem seq_cons_runs {first : Code limits} {rest : List (Code limits)} {b m out : Board limits}
    (head : ∃ actions, Runs first b (m,true) actions)
    (tail : ∃ actions, Runs (InkGcd.seq rest) m (out,true) actions) :
    ∃ actions, Runs (InkGcd.seq (first :: rest)) b (out,true) actions :=
  runs_then head tail

theorem walk_at (b : Board limits) (p q : Site) (d : UnitStep) (n : Nat)
    (dest : offsetAfter p d 1 n = q) :
    ∃ actions, Runs (walkBy d n) (atSite b p) (atSite b q,true) actions := by
  simpa [dest, atSite] using walk_to (atSite b p) d n

theorem sweep_at (b : Board limits) (p q : Site) (sensor : Sensor limits)
    (d : UnitStep) (stride n : Nat)
    (dest : offsetAfter p d stride n = q)
    (guide : ∀ i ≤ n, sees (atSite b (offsetAfter p d stride i)) sensor = decide (i < n)) :
    ∃ actions, Runs (.sweep sensor (walkBy d stride) .stop) (atSite b p) (atSite b q,true) actions := by
  have same : ∀ i : Nat, atSite (atSite b p) (offsetAfter (atSite b p).pos d stride i) =
      atSite b (offsetAfter p d stride i) := fun _ => rfl
  simpa [same, dest] using
    sweep_to (atSite b p) sensor d stride n (by simpa only [same] using guide)

theorem source_rewind (l : FerryLane) (ds : List Digit) (b : Board limits) (count : Nat)
    (within : count ≤ ds.length)
    (source : ∀ j : Int, -1 ≤ j → read b (l.sourceX j) l.sourceY = inputDigit ds j) :
    ∃ actions, Runs (rewindProduct l.upper) (atSite b (l.sourceX count,l.top))
      (atSite b (l.base,l.top),true) actions := by
  apply sweep_at b _ _ (.occupied (previousProduct l.upper)) west l.stride count
  · cases h : l.upper <;> simp [offsetAfter, shift, FerryLane.stride, FerryLane.sourceX, h] <;> omega
  · intro i le
    let j : Int := (count : Int)-i-1
    have addr : shift (offsetAfter (l.sourceX count,l.top) west l.stride i)
        (previousProduct l.upper).val = (l.sourceX j,l.sourceY) := by
      cases h : l.upper <;>
        simp [offsetAfter, shift, previousProduct, FerryLane.stride, FerryLane.sourceX, FerryLane.sourceY, h, j] <;> omega
    simp only [sees, sample, atSite]
    rw [addr]
    change (read b (l.sourceX j) l.sourceY).isSome = _
    rw [source _ (by dsimp [j]; omega)]
    by_cases inside : i < count
    · have nonnegative : 0 ≤ j := by dsimp [j]; omega
      have bounded : j.toNat < ds.length := by dsimp [j]; omega
      simp [inputDigit, nonnegative, inside, List.getElem?_eq_getElem bounded]
    · have negative : ¬ 0 ≤ j := by dsimp [j]; omega
      simp [inputDigit, negative, inside]

theorem westGuide (l : FerryLane) (b : Board limits) (x : Int)
    (lower : -10 ≤ x) (upper : x ≤ l.panel)
    (rail : ∀ u : Int, -11 ≤ u → u ≤ l.panel+1 →
      read b u (l.top+4) =
        if -10 ≤ u ∧ u ≤ l.panel then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none) :
    ∃ actions, Runs (scan (offset (-1) 4) west) (atSite b (x,l.top))
      (atSite b (-10,l.top),true) actions := by
  apply sweep_at b _ _ (.occupied (offset (-1) 4)) west 1 (x+10).toNat
  · simp [offsetAfter,shift]; omega
  · intro i le
    let u := x-(i : Int)-1
    have atPort : shift (offsetAfter (x,l.top) west 1 i) (offset (-1) 4).val = (u,l.top+4) := by
      simp [offsetAfter,shift,u,Int.sub_eq_add_neg,Int.add_assoc]
    simp only [sees, sample, atSite]
    rw [atPort]
    change (read b u (l.top+4)).isSome = _
    rw [rail _ (by dsimp [u]; omega) (by dsimp [u]; omega)]
    by_cases inside : i < (x+10).toNat
    · simp [show -10 ≤ u ∧ u ≤ l.panel by dsimp [u]; omega, inside]
    · simp [show ¬(-10 ≤ u ∧ u ≤ l.panel) by dsimp [u]; omega, inside]

private theorem southGuide (l : FerryLane) (b : Board limits)
    (rail : ∀ v : Int, 4 ≤ v → v ≤ l.top+1 →
      (read b (-10) v).isSome = decide (5 ≤ v ∧ v ≤ l.top)) :
    ∃ actions, Runs (scan (offset 0 (-1)) south) (atSite b (-10,l.top))
      (atSite b (-10,5),true) actions := by
  have top := l.topBound
  apply sweep_at b _ _ (.occupied (offset 0 (-1))) south 1 (l.top-5).toNat
  · simp [offsetAfter,shift]; omega
  · intro i le
    let v := l.top-(i : Int)-1
    have atPort : shift (offsetAfter (-10,l.top) south 1 i) (offset 0 (-1)).val = (-10,v) := by
      simp [offsetAfter,shift,v,Int.sub_eq_add_neg,Int.add_assoc]
    simp only [sees, sample, atSite]
    rw [atPort]
    change (read b (-10) v).isSome = _
    rw [rail _ (by dsimp [v]; omega) (by dsimp [v]; omega)]
    congr 1
    apply propext
    dsimp [v]
    omega

private theorem destinationScan (b : Board limits) (height : Int) (ds : List Digit)
    (count : Nat) (within : count ≤ ds.length) (heightBound : height.natAbs ≤ 4)
    (backward : Bool)
    (row : ∀ x : Int, (backward = true → x < (count : Int)) →
      read b x height = transportedDigit ds count x) :
    let d := if backward then west else east
    let start : Int := if backward then count else 0
    let finish : Int := if backward then 0 else count
    let port := offset (if backward then -1 else 0) height (by constructor; cases backward <;> decide; exact heightBound)
    ∃ actions, Runs (scan port d) (atSite b (start,0)) (atSite b (finish,0),true) actions := by
  dsimp only
  let d := if backward then west else east
  let start : Int := if backward then count else 0
  let finish : Int := if backward then 0 else count
  let port := offset (if backward then -1 else 0) height (by constructor; cases backward <;> decide; exact heightBound)
  change ∃ actions, Runs (scan port d) (atSite b (start,0)) (atSite b (finish,0),true) actions
  apply sweep_at b _ _ (.occupied port) d 1 count
  · cases backward <;> simp [d,start,finish,offsetAfter,shift] <;> omega
  · intro i le
    let x : Int := if backward then (count : Int)-i-1 else i
    have addr : shift (offsetAfter (start,0) d 1 i) port.val = (x,height) := by
      cases backward <;> simp [start,d,port,x,offsetAfter,shift,Int.sub_eq_add_neg,Int.add_assoc]
    simp only [sees,sample,atSite]
    rw [addr]
    change (read b x height).isSome = _
    rw [row _ (by intro h; simp [x,h]; omega)]
    by_cases inside : i < count
    · have lower : 0 ≤ x := by cases backward <;> simp [x] <;> omega
      have upper : x.toNat < count := by cases backward <;> simp [x] <;> omega
      have digit : x.toNat < ds.length := by omega
      have before : x < (count : Int) := by omega
      simp [transportedDigit,inputDigit,before,lower,inside,List.getElem?_eq_getElem digit]
    · have outside : ¬(0 ≤ x ∧ x.toNat < count) := by
        cases backward <;> simp [x] <;> omega
      by_cases lower : 0 ≤ x
      · have after : ¬ x < (count : Int) := by omega
        simp [transportedDigit, after, inside]
      · simp [transportedDigit, inputDigit, lower, inside]

private theorem northGuide (l : FerryLane) (b : Board limits)
    (rail : ∀ v : Int, 4 ≤ v → v ≤ l.top+1 →
      (read b (-10) v).isSome = decide (5 ≤ v ∧ v ≤ l.top)) :
    ∃ actions, Runs (scan (offset 0 1) north) (atSite b (-10,5))
      (atSite b (-10,l.top),true) actions := by
  have top := l.topBound
  apply sweep_at b _ _ (.occupied (offset 0 1)) north 1 (l.top-5).toNat
  · simp [offsetAfter,shift]; omega
  · intro i le
    let v := 6+(i : Int)
    have atPort : shift (offsetAfter (-10,5) north 1 i) (offset 0 1).val = (-10,v) := by
      simp [offsetAfter,shift,v]; omega
    simp only [sees,sample,atSite]
    rw [atPort]
    change (read b (-10) v).isSome = _
    rw [rail _ (by dsimp [v]; omega) (by dsimp [v]; omega)]
    congr 1
    apply propext
    dsimp [v]
    omega

private theorem sentSweep (l : FerryLane) (b : Board limits) (count : Nat)
    (sent : ∀ j : Nat, read b (l.sourceX j+1) l.sourceY =
      if j < count then some (digitGlyph 1) else none) :
    ∃ actions, Runs (.sweep (.occupied (if l.upper then offset 1 3 else offset 1 (-3)))
        (walkBy east l.stride) .stop) (atSite b (l.base,l.top))
      (atSite b (l.sourceX count,l.top),true) actions := by
  let port : Offset limits := if l.upper then offset 1 3 else offset 1 (-3)
  apply sweep_at b _ _ (.occupied port) east l.stride count
  · simp [offsetAfter,shift,FerryLane.sourceX,Int.mul_comm]
  · intro i le
    have addr : shift (offsetAfter (l.base,l.top) east l.stride i) port.val =
        (l.sourceX i+1,l.sourceY) := by
      cases h : l.upper <;> simp [port,h,offsetAfter,shift,FerryLane.sourceX,FerryLane.sourceY,Int.mul_comm]
    simp only [sees,sample,atSite]
    rw [addr]
    change (read b (l.sourceX i+1) l.sourceY).isSome = _
    rw [sent]
    by_cases inside : i < count <;> simp [inside]

private theorem homeGuide (l : FerryLane) (b : Board limits)
    (rail : ∀ u : Int, -11 ≤ u → u ≤ l.panel+1 →
      read b u (l.top+4) =
        if -10 ≤ u ∧ u ≤ l.panel then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none) :
    ∃ actions, Runs (if l.upper then guided (offset 1 4) 19 east else scan (offset 1 4) east)
      (atSite b (-10,l.top)) (atSite b (l.base,l.top),true) actions := by
  let port : Offset limits := offset 1 4
  let sensor : Sensor limits := if l.upper then .isGlyph port 19 else .occupied port
  have nonnegative : 0 ≤ l.base := by have := l.panelBound; unfold FerryLane.base; split <;> omega
  have range : l.base ≤ l.panel := by
    have := l.panelBound
    unfold FerryLane.base
    split <;> omega
  have code : (if l.upper then guided port 19 east else scan port east) =
      .sweep sensor (walkBy east 1) .stop := by
    cases h : l.upper <;> simp [sensor,h] <;> rfl
  rw [show (offset 1 4 : Offset limits) = port from rfl, code]
  apply sweep_at b _ _ sensor east 1 (l.base+10).toNat
  · simp [offsetAfter,shift]; omega
  · intro i le
    let u : Int := (i : Int)-9
    have addr : shift (offsetAfter (-10,l.top) east 1 i) port.val = (u,l.top+4) := by
      simp [offsetAfter,shift,port,u]; omega
    have lower : -10 ≤ u := by dsimp [u]; omega
    have upper : u ≤ l.panel+1 := by dsimp [u]; omega
    have readAt := rail u (by omega) upper
    have within : u ≤ l.base ↔ i < (l.base+10).toNat := by dsimp [u]; omega
    cases h : l.upper
    · have base : l.base = l.panel := by simp [FerryLane.base,h]
      simp only [sensor,h,Bool.false_eq_true,ite_false,sees,sample,atSite]
      rw [addr]
      change (read b u (l.top+4)).isSome = _
      rw [readAt]
      by_cases ok : u ≤ l.panel
      · simp [lower, ok, within.mp (base ▸ ok)]
      · simp [lower, ok, show ¬ i < (l.base+10).toNat from fun hi => ok (base ▸ within.mpr hi)]
    · have base : l.base = 0 := by simp [FerryLane.base,h]
      simp only [sensor,h,ite_true,sees,sample,atSite]
      rw [addr]
      change (read b u (l.top+4) == some (19 : Glyph limits)) = _
      rw [readAt]
      by_cases ok : u ≤ 0
      · simp [lower,ok,show u ≤ l.panel by omega,within.mp (base ▸ ok)]
      · have outside : ¬ i < (l.base+10).toNat := fun hi => ok (base ▸ within.mpr hi)
        by_cases panel : u ≤ l.panel
        · simp [lower,panel,ok,outside] <;> decide
        · simp [lower,panel,outside]

def inkAt (b : Board limits) (p : Site) (g : Glyph limits) : Board limits :=
  {b with ink := fun q => if q = p then some g else b.ink q}

theorem read_inkAt (b : Board limits) (p : Site) (g : Glyph limits) (x y : Int) :
    read (inkAt b p g) x y = if (x,y) = p then some g else read b x y := rfl

theorem stamp_at (b : Board limits) (p : Site) (port : Offset limits) (d : Digit)
    (fresh : b.ink (shift p port.val) = none) :
    ∃ actions, Runs (InkReduction.stampAt port d) (atSite b p)
      (atSite (inkAt b (shift p port.val) (digitGlyph d)) p,true) actions :=
  stamp_runs (atSite b p) port d fresh


private theorem sentUpdated {l ds count b} (source : FerryRows l ds count b) :
    ∀ j : Nat, read (inkAt b (l.sourceX count+1,l.sourceY) (digitGlyph 1))
      (l.sourceX j+1) l.sourceY = if j < count+1 then some (digitGlyph 1) else none := by
  intro j
  rw [read_inkAt]
  by_cases eq : j = count
  · subst j
    simp
  · have ne : (l.sourceX j+1,l.sourceY) ≠ (l.sourceX count+1,l.sourceY) := by
      intro contrary
      have x := congrArg Prod.fst contrary
      cases h : l.upper <;>
        simp [FerryLane.sourceX,FerryLane.stride,h] at x <;> omega
    rw [ite_eq_right ne,source.sent]
    by_cases earlier : j < count
    · simp [earlier,show j < count+1 by omega]
    · simp [earlier,show ¬ j < count+1 by omega]

private theorem digitUpdated {l ds count b d} (source : FerryRows l ds count b)
    (digit : ds[count]? = some d) :
    ∀ x : Int, read (inkAt b (count,l.targetY) (digitGlyph d)) x l.targetY =
      transportedDigit ds (count+1) x := by
  intro x
  rw [read_inkAt]
  by_cases eq : x = (count : Int)
  · subst x
    simp [transportedDigit,inputDigit,digit] <;> omega
  · have same : x < (count : Int) ↔ x < (↑(count+1) : Int) := by omega
    simp [eq,source.destination,transportedDigit,same]

private theorem sourceAbove (l : FerryLane) : 7 ≤ l.sourceY := by
  have := l.topBound
  cases h : l.upper <;> simp [FerryLane.sourceY,h] <;> omega

private theorem targetBelow (l : FerryLane) : l.targetY ≤ 0 := by
  cases h : l.numerator <;> simp [FerryLane.targetY,h]

private theorem sourceX_nonnegative (l : FerryLane) (n : Nat) : 0 ≤ l.sourceX n := by
  have := l.panelBound
  cases h : l.upper <;> simp [FerryLane.sourceX,FerryLane.base,FerryLane.stride,h] <;> omega

private theorem markApart (l : FerryLane) (i : Int) (n : Nat) :
    l.sourceX i ≠ l.sourceX n+1 := by
  cases h : l.upper <;> simp [FerryLane.sourceX,FerryLane.stride,h] <;> omega

private theorem sourceBelowGuide (l : FerryLane) : l.sourceY < l.top+4 := by
  cases h : l.upper <;> simp [FerryLane.sourceY,h]

/-- Each trip adds the consumed mark and the selected digit. The claimed source
and destination are actual ink locations, and all other ink is preserved. -/
theorem ferryDigit_runs {l ds count b d} (valid : FerryRows l ds count b)
    (selected : ds[count]? = some d) :
    ∃ out actions, Runs (ferryDigit l.upper l.numerator d) b (out,true) actions ∧
      FerryRows l ds (count+1) out ∧
      ∀ site, site ≠ (l.sourceX count+1,l.sourceY) → site ≠ ((count : Int),l.targetY) →
        out.ink site = b.ink site := by
  let source := (l.sourceX count+1,l.sourceY)
  let target : Site := (count,l.targetY)
  let marked := inkAt b source (digitGlyph 1)
  let loaded := inkAt marked target (digitGlyph d)
  let next := (l.sourceX (count+1 : Nat),l.top)
  let out := atSite loaded next
  have below := targetBelow l
  have above := sourceAbove l
  have guide := sourceBelowGuide l
  have nonnegative := sourceX_nonnegative l count
  have panel := l.panelBound
  have baseBounds : 0 ≤ l.base ∧ l.base ≤ l.panel := by
    cases h : l.upper <;> simp [FerryLane.base,h,panel]
  have markedSource : ∀ j, -1 ≤ j → read marked (l.sourceX j) l.sourceY = inputDigit ds j := by
    intro j within
    rw [read_inkAt]
    simp [source,markApart,valid.source j within]
  have markedHorizontal : ∀ u, -11 ≤ u → u ≤ l.panel+1 →
      read marked u (l.top+4) =
        if -10 ≤ u ∧ u ≤ l.panel then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none := by
    intro u lo hi
    rw [read_inkAt]
    simp [source,show l.top+4 ≠ l.sourceY by omega,valid.horizontal u lo hi]
  have loadedHorizontal : ∀ u, -11 ≤ u → u ≤ l.panel+1 →
      read loaded u (l.top+4) =
        if -10 ≤ u ∧ u ≤ l.panel then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none := by
    intro u lo hi
    have := l.topBound
    rw [read_inkAt]
    simp [target,show l.top+4 ≠ l.targetY by omega,markedHorizontal u lo hi]
  have markedVertical : ∀ v, 4 ≤ v → v ≤ l.top+1 →
      (read marked (-10) v).isSome = decide (5 ≤ v ∧ v ≤ l.top) := by
    intro v lo hi
    rw [read_inkAt]
    simp [source,show (-10 : Int) ≠ l.sourceX count+1 by omega,valid.vertical v lo hi]
  have loadedVertical : ∀ v, 4 ≤ v → v ≤ l.top+1 →
      (read loaded (-10) v).isSome = decide (5 ≤ v ∧ v ≤ l.top) := by
    intro v lo hi
    rw [read_inkAt]
    simp [target,show (-10 : Int) ≠ (count : Int) by omega,markedVertical v lo hi]
  have markedDestination : ∀ x, read marked x l.targetY = transportedDigit ds count x := by
    intro x
    rw [read_inkAt]
    simp [source,show l.targetY ≠ l.sourceY by omega,valid.destination]
  have loadedDestination : ∀ x, read loaded x l.targetY = transportedDigit ds (count+1) x := by
    intro x
    rw [read_inkAt,read_inkAt]
    have different : l.targetY ≠ l.sourceY := by omega
    have update := digitUpdated valid selected x
    rw [read_inkAt] at update
    simpa [target,source,different] using update
  have loadedSent : ∀ j : Nat, read loaded (l.sourceX j+1) l.sourceY =
      if j < count+1 then some (digitGlyph 1) else none := by
    intro j
    rw [read_inkAt]
    simpa [target,show l.sourceY ≠ l.targetY by omega] using sentUpdated valid j
  have total : count < ds.length := List.getElem?_eq_some_iff.mp selected |>.1
  suffices executed : ∃ actions, Runs (ferryDigit l.upper l.numerator d) b (out,true) actions by
    obtain ⟨actions, ran⟩ := executed
    refine ⟨out,actions,ran,?_,?_⟩
    · refine ⟨rfl,?_,loadedSent,loadedDestination,loadedHorizontal,loadedVertical⟩
      intro j within
      change read loaded (l.sourceX j) l.sourceY = _
      rw [read_inkAt]
      simp [target,show l.sourceY ≠ l.targetY by omega,markedSource j within]
    · intro site src dst
      simp [out,atSite,loaded,marked,inkAt,src,dst,source,target]
  · let consumed : Offset limits := if l.upper then offset 1 3 else offset 1 (-3)
    let destination : Offset limits := if l.numerator then offset 0 (-2) else offset 0 0
    have sourceAddr : shift (l.sourceX count,l.top) consumed.val = source := by
      cases h : l.upper <;> simp [consumed,h,shift,source,FerryLane.sourceY]
    have destAddr : shift (count,0) destination.val = target := by
      cases h : l.numerator <;> simp [destination,h,shift,target,FerryLane.targetY]
    have orig : atSite b (l.sourceX count,l.top) = b := by apply Board.mk.injEq .. |>.mpr; exact ⟨rfl,valid.cursor.symm⟩
    unfold ferryDigit
    apply seq_cons_runs
    · rw [← orig]
      have blank : b.ink source = none := by
        change read b (l.sourceX count+1) l.sourceY = none
        rw [valid.sent]
        simp
      simpa only [sourceAddr] using stamp_at b (l.sourceX count,l.top) consumed 1 (sourceAddr.symm ▸ blank)
    apply seq_cons_runs (source_rewind l ds marked count (by omega) markedSource)
    apply seq_cons_runs (westGuide l marked l.base (by omega) baseBounds.2 markedHorizontal)
    apply seq_cons_runs (southGuide l marked markedVertical)
    apply seq_cons_runs (walk_at marked (-10,5) (-10,0) south 5 (by decide))
    apply seq_cons_runs (walk_at marked (-10,0) (0,0) east 10 (by decide))
    have height : l.targetY.natAbs ≤ 4 := by cases h : l.numerator <;> simp [FerryLane.targetY,h]
    apply seq_cons_runs (show ∃ actions, Runs (scan destination east) (atSite marked (0,0))
        (atSite marked (count,0),true) actions by
      cases h : l.numerator <;>
        simpa [destination,h,FerryLane.targetY] using
          destinationScan marked l.targetY ds count (by omega) height false (fun x _ => markedDestination x))
    apply seq_cons_runs
    · have blank : marked.ink target = none := by
        change read marked count l.targetY = none
        rw [markedDestination]
        simp [transportedDigit]
      simpa only [destAddr] using stamp_at marked (count,0) destination d (destAddr.symm ▸ blank)
    apply seq_cons_runs (show ∃ actions, Runs
        (scan (if l.numerator then offset (-1) (-2) else offset (-1) 0) west)
        (atSite loaded (count,0)) (atSite loaded (0,0),true) actions by
      cases h : l.numerator <;>
        simpa [h,FerryLane.targetY] using
          destinationScan loaded l.targetY ds count (by omega) height true (fun x before => by
            have bound := before rfl
            rw [loadedDestination]
            simp [transportedDigit,bound,show x < (count : Int)+1 by omega]))
    apply seq_cons_runs (walk_at loaded (0,0) (-10,0) west 10 (by decide))
    apply seq_cons_runs (walk_at loaded (-10,0) (-10,5) north 5 (by decide))
    apply seq_cons_runs (northGuide l loaded loadedVertical)
    apply seq_cons_runs (homeGuide l loaded loadedHorizontal)
    apply seq_cons_runs
    · simpa [out,next,FerryLane.stride] using sentSweep l loaded (count+1) loadedSent
    · exact ⟨[], ⟨1, [], rfl⟩⟩

/-- A complete ferry copies every digit in order and leaves the rest of the
worksheet untouched except for the corresponding sent marks. -/
theorem ferry_runs {l ds b} (ready : FerryRows l ds 0 b) :
    ∃ out actions, Runs (ferry l.upper l.numerator) b (out,true) actions ∧
      FerryRows l ds ds.length out ∧
      ∀ site, site.2 ≠ l.targetY →
        (∀ j : Nat, site ≠ (l.sourceX j+1,l.sourceY)) → out.ink site = b.ink site := by
  let port : Offset limits := if l.upper then offset 0 3 else offset 0 (-3)
  let frame (out : Board limits) := ∀ site : Site, site.2 ≠ l.targetY →
    (∀ j : Nat, site ≠ (l.sourceX j+1,l.sourceY)) → out.ink site = b.ink site
  let invariant (rest : List Digit) (out : Board limits) :=
    ∃ count, count ≤ ds.length ∧ rest = ds.drop count ∧ FerryRows l ds count out ∧ frame out
  have visible (rest) (out) (valid : invariant rest out) :
      sample out port = rest.head?.map digitGlyph := by
    obtain ⟨count,_,rfl,rows,_⟩ := valid
    simpa [List.head?_eq_getElem?,List.getElem?_drop] using rows.visible
  have step (d rest out) (valid : invariant (d :: rest) out) :
      ∃ mid actions, Runs (ferryDigit l.upper l.numerator d) out (mid,true) actions ∧
        invariant rest mid := by
    obtain ⟨count,within,remaining,rows,oldFrame⟩ := valid
    have digit : ds[count]? = some d := by
      have seen := congrArg List.head? remaining
      simpa [List.head?_eq_getElem?,List.getElem?_drop] using seen.symm
    have inside := List.getElem?_eq_some_iff.mp digit |>.1
    have tail : rest = ds.drop (count+1) := by
      have changeTail := congrArg (List.drop 1) remaining
      simpa [List.drop_drop] using changeTail
    obtain ⟨mid,acts,ran,copied,unchanged⟩ := ferryDigit_runs rows digit
    exact ⟨mid,acts,ran,count+1,by omega,tail,copied,fun site y nz =>
      (unchanged site (nz count) (fun eq => y (congrArg Prod.snd eq))).trans (oldFrame site y nz)⟩
  obtain ⟨out,acts,ran,count,within,done,rows,same⟩ :=
    InkReduction.forDigits_runs port (ferryDigit l.upper l.numerator) invariant visible step ds b
      ⟨0,by omega,by simp,ready,fun _ _ _ => rfl⟩
  have finished : count = ds.length := by
    have length := congrArg List.length done
    simp at length
    omega
  exact ⟨out,acts,ran,finished ▸ rows,same⟩

private def zeroExtended (b : Board limits) (start count : Nat) : Board limits :=
  {b with ink := fun (x,y) =>
    if y = -2 ∧ (start : Int) ≤ x ∧ x < (start+count : Nat)
    then some (digitGlyph 0) else b.ink (x,y)}

/-- Padding is a visible one-place-at-a-time pass driven by the lower row. -/
theorem padNumerator_runs (b : Board limits) (start stop : Nat)
    (widths : start ≤ stop) (lower : ∀ i : Nat, (read b i 0).isSome = decide (i < stop))
    (upperBlank : ∀ i : Nat, start ≤ i → read b i (-2) = none)
    (cursor : b.pos = ((start : Int),0)) :
    ∃ actions, Runs (.sweep (.occupied (offset 0 0))
      (append (InkReduction.stampAt (offset 0 (-2)) 0) (.move east .stop)) .stop) b
      (atSite (zeroExtended b start (stop-start)) (stop,0),true) actions := by
  let inv (i : Nat) (c : Board limits) := c = atSite (zeroExtended b start i) (↑(start+i),0)
  let body : Code limits := append (InkReduction.stampAt (offset 0 (-2)) 0) (.move east .stop)
  have step (i : Nat) (inside : i < stop-start) (c : Board limits) (state : inv i c) :
      sees c (.occupied (offset 0 0)) = true ∧ ∃ out actions,
        Runs body c (out,true) actions ∧ inv (i+1) out := by
    change c = _ at state
    subst c
    have bound : start+i < stop := by omega
    have test : sees (atSite (zeroExtended b start i) (↑(start+i),0))
        (.occupied (offset 0 0)) = true := by
      simpa [sees,sample,shift,atSite,zeroExtended,InkDecimal.read,bound] using lower (start+i)
    let written := write (atSite (zeroExtended b start i) (↑(start+i),0))
      (offset 0 (-2)) (digitGlyph 0)
    have fresh : sample (atSite (zeroExtended b start i) (↑(start+i),0)) (offset 0 (-2)) = none := by
      simpa [sample,shift,atSite,zeroExtended,InkDecimal.read] using upperBlank (start+i) (by omega)
    have switched : written.ink = (zeroExtended b start (i+1)).ink := by
      funext site
      rcases site with ⟨x,y⟩
      simp only [written,write,atSite,zeroExtended,shift,Int.add_zero,Int.zero_add,Prod.mk.injEq]
      by_cases atMark : x = (start+i : Nat) ∧ y = -2
      · obtain ⟨rfl,rfl⟩ := atMark
        simp <;> omega
      · rw [ite_eq_right atMark]
        congr 1
        apply propext
        omega
    obtain ⟨actions,ran⟩ := runs_then (stamp_runs _ _ 0 fresh) (walk_at written
      (↑(start+i),0) (↑(start+(i+1)),0) east 1 (by simp [offsetAfter,shift]; omega))
    exact ⟨test,_,actions,ran,Board.mk.injEq .. |>.mpr ⟨switched,rfl⟩⟩
  have done (c : Board limits) (state : inv (stop-start) c) :
      sees c (.occupied (offset 0 0)) = false := by
    change c = _ at state
    rw [state]
    have atStop : start+(stop-start) = stop := by omega
    simpa [atStop,sees,sample,shift,atSite,zeroExtended,InkDecimal.read] using lower stop
  have entered : inv 0 b := by
    apply Board.mk.injEq .. |>.mpr
    refine ⟨?_,by simpa using cursor⟩
    funext site
    rcases site with ⟨x,y⟩
    simp [zeroExtended] <;> omega
  obtain ⟨out,actions,ran,exit⟩ :=
    sweep_runs (.occupied (offset 0 0)) body inv (stop-start) step done b entered
  change out = _ at exit
  have atStop : start+(stop-start) = stop := by omega
  rw [atStop] at exit
  exact ⟨actions,exit ▸ ran⟩

/-- The last sweep rewinds from the spare high zero to the reducer origin. -/
theorem finishOperands_runs {l sentDigits b} (upper : l.upper = true)
    (copied : FerryRows l sentDigits sentDigits.length b)
    (ds den : List Digit)
    (row : ∀ x : Int, read b x (-2) = transportedDigit ds ds.length x) (widths : ds.length ≤ den.length)
    (lower : ∀ x : Int, read b x 0 = inputDigit den x) :
    ∃ out actions, Runs finishOperands b (out,true) actions ∧ out.pos = (0,0) ∧
      (∀ x : Int, read out x (-2) =
        if 0 ≤ x ∧ x ≤ (den.length : Int) then some ((inputDigit ds x).getD (digitGlyph 0))
        else none) ∧
      (∀ x : Int, read out x 0 =
        if x = (den.length : Int) then some (digitGlyph 0) else inputDigit den x) ∧
      (∀ x y, y ≠ -2 → y ≠ 0 → read out x y = read b x y) := by
  let w := den.length
  let padded := zeroExtended b ds.length (w-ds.length)
  let bottom := inkAt padded (↑w,0) (digitGlyph 0)
  let both := inkAt bottom (↑w,-2) (digitGlyph 0)
  let out := atSite both (0,0)
  have source : atSite b (l.sourceX sentDigits.length,l.top) = b :=
    Board.mk.injEq .. |>.mpr ⟨rfl,copied.cursor.symm⟩
  have paddedLower (x : Int) : read padded x 0 = inputDigit den x := by
    simpa [padded, zeroExtended, InkDecimal.read] using lower x
  have wide : ds.length+(w-ds.length) = w := by omega
  have paddedUpper (x : Int) : read padded x (-2) =
      if (ds.length : Int) ≤ x ∧ x < (w : Int) then some (digitGlyph 0)
      else transportedDigit ds ds.length x := by
    change (if (-2 : Int) = -2 ∧ (ds.length : Int) ≤ x ∧ x < (ds.length+(w-ds.length) : Nat) then
      some (digitGlyph 0) else read b x (-2)) = _
    simp [wide,row]
  have bottomRow (x : Int) : read bottom x 0 =
      if x = (w : Int) then some (digitGlyph 0) else inputDigit den x := by
    rw [read_inkAt]
    simp [paddedLower]
  have lowerRow (x : Int) : read both x 0 =
      if x = (w : Int) then some (digitGlyph 0) else inputDigit den x := by
    rw [read_inkAt]
    simpa using bottomRow x
  have upperRow (x : Int) : read both x (-2) =
      if 0 ≤ x ∧ x ≤ (w : Int) then some ((inputDigit ds x).getD (digitGlyph 0))
        else none := by
    rw [read_inkAt,read_inkAt]
    simp only [Prod.mk.injEq, and_true]
    rw [paddedUpper]
    by_cases negative : x < 0
    · simp [transportedDigit,inputDigit,show ¬ 0 ≤ x by omega,show x ≠ (w : Int) by omega,
        show ¬ (ds.length : Int) ≤ x by omega]
    · by_cases existing : x < (ds.length : Int)
      · simp [transportedDigit,inputDigit,existing,
          show 0 ≤ x by omega,show x ≤ (w : Int) by omega,show x ≠ (w : Int) by omega,
          show ¬ (ds.length : Int) ≤ x by omega]
      · have noDigit : inputDigit ds x = none := by
          simp [inputDigit,List.getElem?_eq_none (show ds.length ≤ x.toNat by omega)]
        by_cases high : x < (w : Int)
        · simp [noDigit,show 0 ≤ x by omega,show x ≤ (w : Int) by omega,
            show x ≠ (w : Int) by omega,show (ds.length : Int) ≤ x by omega,high]
        · by_cases eq : x = (w : Int)
          · subst x
            simp [noDigit]
          · simp [transportedDigit,noDigit,eq,high,show ¬ x ≤ (w : Int) by omega]
  suffices executed : ∃ actions, Runs finishOperands b (out,true) actions by
    obtain ⟨actions,ran⟩ := executed
    refine ⟨out,actions,ran,rfl,upperRow,lowerRow,?_⟩
    intro x y high low
    change read both x y = _
    rw [read_inkAt,read_inkAt]
    simp [padded,zeroExtended,InkDecimal.read,high,low]
  unfold finishOperands
  apply seq_cons_runs
  · rw [← source]
    simpa [upper,FerryLane.base] using source_rewind l sentDigits b sentDigits.length (by omega) copied.source
  apply seq_cons_runs (walk_at b (0,l.top) (-10,l.top) west 10 (by simp [offsetAfter,shift]))
  apply seq_cons_runs (southGuide l b copied.vertical)
  apply seq_cons_runs (walk_at b (-10,5) (-10,0) south 5 (by decide))
  apply seq_cons_runs (walk_at b (-10,0) (0,0) east 10 (by decide))
  apply seq_cons_runs (destinationScan b (-2) ds ds.length (by omega) (by decide) false (fun x _ => row x))
  apply seq_cons_runs (padNumerator_runs (atSite b (↑ds.length,0)) ds.length w widths
    (fun i => by
      change (read b i 0).isSome = _
      rw [lower]
      by_cases inside : i < w
      · simp [inputDigit,inside,List.getElem?_eq_getElem inside]
      · simp [inputDigit,inside,List.getElem?_eq_none (by omega : den.length ≤ i)])
    (fun i after => by
      change read b i (-2) = _
      simp [row,transportedDigit,show ¬ (i : Int) < (ds.length : Int) by omega]) rfl)
  apply seq_cons_runs
  · have fresh : padded.ink (↑w,0) = none := by
      change read padded w 0 = _
      simp [paddedLower,inputDigit,w]
    exact stamp_at padded (↑w,0) (offset 0 0) 0 fresh
  apply seq_cons_runs
  · have fresh : bottom.ink (↑w,-2) = none := by
      change read bottom w (-2) = _
      rw [read_inkAt]
      simp [paddedUpper,transportedDigit,show ¬ (w : Int) < (ds.length : Int) by omega]
    exact stamp_at bottom (↑w,0) (offset 0 (-2)) 0 (by simpa [shift] using fresh)
  apply seq_cons_runs (destinationScan both 0 den w (by omega) (by decide) true (fun x before => by
    have bound := before rfl
    simp [lowerRow,transportedDigit,bound,show x ≠ (w : Int) by omega]))
  exact ⟨[], ⟨1,[],rfl⟩⟩

private theorem paddingValue (ds : List Digit) (n : Nat) :
    digitValue (ds ++ List.replicate n 0) = digitValue ds := by
  have zeros (m : Nat) : digitValue (List.replicate m (0 : Digit)) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,digitValue,ih]
  induction ds with
  | nil => simpa [digitValue] using zeros n
  | cons digit tail ih => simp [digitValue, ih]

/-- A filled ferry feeds the common reduction contract, including visible
zero padding and the spare high column required by the reducer. -/
theorem finish_handoff {l sentDigits b} (upper : l.upper = true)
    (copied : FerryRows l sentDigits sentDigits.length b) (ds den : List Digit)
    (row : ∀ x : Int, read b x (-2) = transportedDigit ds ds.length x)
    (widths : ds.length ≤ den.length) (positive : 0 < digitValue den)
    (lower : ∀ x : Int, read b x 0 = inputDigit den x)
    (clear : ∀ x y, y ≤ 4 → y ≠ -2 → y ≠ 0 → read b x y = none) :
    ∃ out actions, Runs finishOperands b (out,true) actions ∧
      UnreducedHandoff out (digitValue ds) (digitValue den) ∧
      (∀ x y, y ≠ -2 → y ≠ 0 → read out x y = read b x y) := by
  obtain ⟨out,actions,ran,cursor,num,lo,frame⟩ := finishOperands_runs upper copied ds den row widths lower
  let padded := ds ++ List.replicate (den.length-ds.length) (0 : Digit)
  have paddedWidth : padded.length = den.length := by simp [padded]; omega
  let columns := padded.zip den
  have projections : (columns.map Prod.fst = padded) ∧ (columns.map Prod.snd = den) := by
    simp [columns,List.map_fst_zip,List.map_snd_zip,paddedWidth]
  refine ⟨out,actions,ran,⟨⟨columns,⟨cursor,?_,?_,?_⟩,?_,?_⟩,positive⟩,frame⟩
  · simp only [List.map_append,List.map_cons,List.map_nil,projections.1]
    intro x
    simp only [Int.sub_zero, Int.zero_sub]
    change read out x (-2) = if 0 ≤ x then ((padded ++ [0])[x.toNat]?).map digitGlyph else none
    rw [num]
    by_cases neg : 0 ≤ x
    · by_cases active : x < (ds.length : Int)
      · have inside : x.toNat < ds.length := by omega
        simp [inputDigit,neg,show x ≤ (den.length : Int) by omega,List.getElem?_append,paddedWidth,
          show x.toNat < den.length by omega,padded,inside,List.getElem?_eq_getElem inside]
      · by_cases eq : x = (den.length : Int)
        · have outside : ds.length ≤ x.toNat := by omega
          subst x
          simp [inputDigit,paddedWidth,List.getElem?_eq_none (show ds.length ≤ den.length by omega)]
        · by_cases high : x < (den.length : Int)
          · have outside : ds.length ≤ x.toNat := by omega
            simp [inputDigit,neg,show x ≤ (den.length : Int) by omega,List.getElem?_append,paddedWidth,
              show x.toNat < den.length by omega,padded,show ¬ x.toNat < ds.length by omega,
              List.getElem?_eq_none outside,List.getElem?_replicate,
              show x.toNat-ds.length < den.length-ds.length by omega]
          · have after : den.length < x.toNat := by omega
            simp [neg,show ¬ x ≤ (den.length : Int) by omega,List.getElem?_append,paddedWidth,
              show ¬ x.toNat < den.length by omega]
            rw [List.getElem?_eq_none (show ([(0 : Digit)]).length ≤ x.toNat-den.length by simp; omega)]
            rfl
    · simp [neg]
  · simp only [List.map_append,List.map_cons,List.map_nil,projections.2]
    intro x
    simp only [Int.sub_zero, Int.zero_sub]
    change read out x 0 = if 0 ≤ x then ((den ++ [0])[x.toNat]?).map digitGlyph else none
    rw [lo]
    by_cases neg : 0 ≤ x
    · by_cases eq : x = (den.length : Int)
      · simp [eq,List.getElem?_append]
      · by_cases inside : x.toNat < den.length
        · simp [inputDigit,neg,eq,List.getElem?_append,inside]
        · have after : den.length < x.toNat := by omega
          simp [inputDigit,neg,eq,List.getElem?_append,inside]
          rw [List.getElem?_eq_none (show ([(0 : Digit)]).length ≤ x.toNat-den.length by simp; omega)]
          rfl
    · simp [inputDigit,neg,show x ≠ (den.length : Int) by omega]
  · intro x y hy h0 h2
    exact (frame x y h2 h0).trans (clear x y hy h2 h0)
  · rw [InkDivide.inputValue_map,projections.1]
    exact paddingValue ds (den.length-ds.length)
  · rw [InkDivide.inputValue_map,projections.2]

/-- A ferry rewinds along the genuine source digits after delivering the row. -/
theorem ferry_rewind_runs {l ds b} (start : FerryRows l ds 0 b) :
    ∃ out actions,
      Runs (append (ferry l.upper l.numerator) (rewindProduct l.upper)) b (out,true) actions ∧
      out.pos = (l.base,l.top) ∧
      (∀ x, read out x l.targetY = inputDigit ds x) ∧
      (∀ site : Site, site.2 ≠ l.targetY →
        (∀ j : Nat, site ≠ (l.sourceX j+1,l.sourceY)) → out.ink site = b.ink site) := by
  obtain ⟨copied,actions,ran,rows,frame⟩ := ferry_runs start
  have actual : atSite copied (l.sourceX ds.length,l.top) = copied :=
    Board.mk.injEq .. |>.mpr ⟨rfl,rows.cursor.symm⟩
  obtain ⟨moves,rewound⟩ := source_rewind l ds copied ds.length (by omega) rows.source
  rw [actual] at rewound
  obtain ⟨complete,executed⟩ := runs_then ⟨actions,ran⟩ ⟨moves,rewound⟩
  refine ⟨_,complete,executed,rfl,?_,frame⟩
  intro x
  change read copied x l.targetY = _
  rw [rows.destination]
  by_cases inside : x < (ds.length : Int)
  · simp [transportedDigit,inside]
  · have beyond : ds.length ≤ x.toNat := by omega
    simp [transportedDigit,inside,inputDigit,List.getElem?_eq_none beyond]


/-- Transfer both completed products to the common reduction strip. -/
theorem shipProducts_runs (top panel : Int) (railTop : 30 ≤ top) (separated : 0 ≤ panel)
    (num den : List Digit) (b : Board limits)
    (cursor : b.pos = (panel+2*(den.length : Int),top))
    (widths : num.length ≤ den.length) (positive : 0 < digitValue den)
    (clear : ∀ x y : Int, y ≤ 19 → (y ≤ 4 ∨ 0 ≤ x) → read b x y = none)
    (lower : FerryRows ⟨false,false,top,panel,by omega,separated⟩ den 0 (atSite b (panel,top)))
    (upper : FerryRows ⟨true,true,top,panel,by omega,separated⟩ num 0 (atSite b (0,top))) :
    ∃ out actions, Runs shipProducts b (out,true) actions ∧
      UnreducedHandoff out (digitValue num) (digitValue den) ∧
      (∀ x y : Int, 0 ≤ x → 0 < y → y ≤ 19 → read out x y = none) := by
  have height : 10 ≤ top := by omega
  let L : FerryLane := ⟨false,false,top,panel,height,separated⟩
  let U : FerryLane := ⟨true,true,top,panel,height,separated⟩
  obtain ⟨first,rewound⟩ := source_rewind L den b den.length (by omega)
    (fun j h => lower.source j h)
  have start : atSite b (L.sourceX den.length,top) = b :=
    Board.mk.injEq .. |>.mpr ⟨rfl,by simpa [L,FerryLane.sourceX,FerryLane.base,FerryLane.stride] using cursor.symm⟩
  rw [start] at rewound
  obtain ⟨copied,lowerActions,shippedLower,lowerPose,lowerRow,lowerFrame⟩ := ferry_rewind_runs lower
  have moveAway (x y : Int) (outside : y ≠ 0) (row : y ≠ top-3) :
      read copied x y = read b x y := by
    exact lowerFrame (x,y) outside (fun j eq => row (by
      have atY := congrArg Prod.snd eq
      simpa [L,FerryLane.sourceY,Int.sub_eq_add_neg] using atY))
  let beforeUpper := atSite copied (0,top)
  have upperReady : FerryRows U num 0 beforeUpper := by
    refine ⟨rfl,?_,?_,?_,?_,?_⟩
    · intro j bound
      change read copied (U.sourceX j) (top+3) = _
      rw [moveAway _ _ (by omega) (by omega)]
      exact upper.source j bound
    · intro j
      change read copied (U.sourceX j+1) (top+3) = _
      rw [moveAway _ _ (by omega) (by omega)]
      exact upper.sent j
    · intro j
      change read copied j (-2) = _
      rw [moveAway _ _ (by omega) (by omega)]
      exact upper.destination j
    · intro u lo hi
      change read copied u (top+4) = _
      rw [moveAway _ _ (by omega) (by omega)]
      exact upper.horizontal u lo hi
    · intro v lo hi
      change (read copied (-10) v).isSome = _
      have unchanged := lowerFrame (-10,v) (by change 4 ≤ v at lo; change v ≠ 0; omega)
        (fun j eq => by
          have p := congrArg Prod.fst eq
          simp [L,FerryLane.sourceX,FerryLane.base,FerryLane.stride] at p
          omega)
      change read copied (-10) v = read b (-10) v at unchanged
      rw [unchanged]
      exact upper.vertical v lo hi
  obtain ⟨both,upperActions,shippedUpper,done,upperFrame⟩ := ferry_runs upperReady
  have denReady (j : Int) : read both j 0 = inputDigit den j := by
    exact (upperFrame (j,0) (by change (0 : Int) ≠ -2; decide) (fun k eq => by
      have y := congrArg Prod.snd eq
      change (0 : Int) = top+3 at y
      omega)).trans (lowerRow j)
  have clearBoth (x y : Int) (low : y ≤ 19) (side : y ≤ 4 ∨ 0 ≤ x)
      (awayNum : y ≠ -2) (awayDen : y ≠ 0) : read both x y = none := by
    have notUpper (j : Nat) : (x,y) ≠ (U.sourceX j+1,U.sourceY) := by
      intro eq
      have yy := congrArg Prod.snd eq
      change y = top+3 at yy
      omega
    exact (upperFrame (x,y) awayNum notUpper).trans
      ((moveAway x y awayDen (by omega)).trans (clear x y low side))
  obtain ⟨out,ending,finished,handoff,finalFrame⟩ := finish_handoff rfl done num den done.destination widths positive
    denReady (fun x y low ny dy => clearBoth x y (by omega) (.inl low) ny dy)
  suffices ran : ∃ actions, Runs shipProducts b (out,true) actions by
    obtain ⟨actions,ran⟩ := ran
    exact ⟨out,actions,ran,handoff,fun x y east above below =>
      (finalFrame x y (by omega) (by omega)).trans (clearBoth x y below (.inr east) (by omega) (by omega))⟩
  unfold shipProducts
  apply seq_cons_runs (show ∃ actions, Runs (rewindProduct false) b (atSite b (panel,top),true) actions from ⟨first,rewound⟩)
  have atPanel : atSite copied (panel,top) = copied :=
    Board.mk.injEq .. |>.mpr ⟨rfl,lowerPose.symm⟩
  have rail (u : Int) (lo : -11 ≤ u) (hi : u ≤ panel+1) :
      read copied u (top+4) =
        if -10 ≤ u ∧ u ≤ panel then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none := by
    rw [moveAway _ _ (by omega) (by omega)]
    exact upper.horizontal u lo hi
  have westward := westGuide U copied panel (by omega) (by change panel ≤ panel; exact Int.le_refl _) rail
  rw [atPanel] at westward
  have suffix : ∃ actions, Runs (seq [scan (offset (-1) 4) west, walkBy east 10,
      ferry true true,finishOperands]) copied (out,true) actions := by
    apply seq_cons_runs westward
    apply seq_cons_runs (walk_at copied (-10,top) (0,top) east 10 (by simp [offsetAfter,shift]))
    apply seq_cons_runs ⟨upperActions,shippedUpper⟩
    apply seq_cons_runs ⟨ending,finished⟩
    exact ⟨[],⟨1,[],rfl⟩⟩
  change ∃ actions, Runs (append (append (ferry false false) (rewindProduct false))
    (seq [scan (offset (-1) 4) west, walkBy east 10, ferry true true,finishOperands]))
    (atSite b (panel,top)) (out,true) actions
  exact runs_then ⟨lowerActions,shippedLower⟩ suffix

end Grade4.InkFractionArithmetic
