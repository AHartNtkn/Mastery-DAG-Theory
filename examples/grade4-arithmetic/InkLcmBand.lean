import InkLcmLane

/-! Compare the two visible lists and write the next band only on an advance. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkLcm
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy_runs repeat_step repeat_stop)
open InkMultiply (digitAt)
open InkGcd (seq)

abbrev sideX (right : Bool) : Int := if right then 2 else 0

structure VisibleRows (b : Board limits) (y : Int) (w a d left right : Nat) : Prop where
  bases : ∀ side i, i ≤ w → read b (columnX (sideX side) i) (y-4) =
    if i < w then some (digitGlyph (digitAt (if side then d else a) i)) else none
  multiples : ∀ side i, i ≤ w → read b (columnX (sideX side) i) (y-3) =
    if i < w then some (digitGlyph (digitAt (if side then right else left) i)) else none
  leftMargin : ∀ side, read b (sideX side-4) (y-3) = none

structure BandReady (b : Board limits) (y : Int) (w a d left right : Nat) : Prop where
  cursor : b.pos = (0,y)
  visible : VisibleRows b y w a d left right
  clear : ∀ u v : Int, -4 ≤ u → y-2 ≤ v → read b u v = none

theorem laneBounds (x y : Int) (w : Nat) (u v : Int)
    (used : touchedByLane x y w u v) :
    x ≤ u ∧ y+1 ≤ v ∧ v ≤ y+4 ∧ ((u-x)%4 = 0 ∨ (u-x)%4 = 1) := by
  rcases used with eq | ⟨i,_,address⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp
  · simp only [writtenByColumn,columnX,Prod.mk.injEq] at address
    omega

private theorem laneSentinel (x y : Int) (w : Nat) (v u : Int)
    (row : v = y+3 ∨ v = y+4) (atEnd : u < x ∨ columnX x w ≤ u)
    (used : touchedByLane x y w u v) : False := by
  rcases used with eq | ⟨i,before,address⟩
  · simp [Prod.mk.injEq] at eq
    omega
  · simp only [writtenByColumn,columnX,Prod.mk.injEq] at address
    unfold columnX at atEnd
    omega

private theorem seq_step {p : Code limits} {rest : List (Code limits)} {b m out : Board limits}
    (head : ∃ actions, Runs p b (m,true) actions)
    (tail : ∃ actions, Runs (seq rest) m (out,true) actions) :
    ∃ actions, Runs (seq (p :: rest)) b (out,true) actions :=
  runs_then head tail

private theorem no_moves (b : Board limits) : ∃ actions, Runs (seq []) b (b,true) actions :=
  ⟨[],⟨1,[],rfl⟩⟩

private theorem climb_eq_walk (h : Nat) : climb h = InkDivide.walkBy north h := by
  induction h <;> simp [climb,InkDivide.walkBy, *]

/-- A legal nonterminal branch writes both new lists and carries both fixed
bases to the next band. -/
theorem update_runs (adv : Bool) (b : Board limits) (y : Int) (w a d left right : Nat)
    (position : b.pos = (columnX 0 w,y))
    (rows : VisibleRows b y w a d left right)
    (above : ∀ u v : Int, -4 ≤ u → y < v → read b u v = none) :
    ∃ out acts, Runs (update adv) b (out,true) acts ∧
      BandReady out (y+7) w a d (if adv then a+left else left) (if !adv then d+right else right) := by
  obtain ⟨start,back,rewound,same,startPos⟩ := retreat_runs b 0 y w position
    (rows.leftMargin false) (fun i within => by
      simpa [sideX,within] using congrArg Option.isSome (rows.multiples false i (by omega)))
  have oldRow (side : Bool) (i : Nat) (inside : i ≤ w) :
      read start (columnX (sideX side) i) (y-3) =
        if i < w then some (digitGlyph (digitAt (if side then right else left) i)) else none := by
    simpa [InkDecimal.read,same] using rows.multiples side i inside
  obtain ⟨middle,first,ranFirst,middlePos,baseL,numberL,frameL⟩ := lane_runs adv start 0 y w a left
    startPos
    (fun i inside => by simpa [InkDecimal.read,same,inside,sideX,columnX] using rows.bases false i (by omega))
    (fun i inside => oldRow false i inside)
    (by simpa [InkDecimal.read,same,sideX] using rows.leftMargin false)
    (fun u v used => by
      have bounds := laneBounds _ _ _ _ _ used
      simpa [InkDecimal.read,same] using above u v (by omega) (by omega))
  obtain ⟨onRight,eastward,movedEast,rightInk,rightPos⟩ := walkBy_runs east 2 middle
  have rightStart : onRight.pos = (2,y) := by simp [rightPos,middlePos,shift]
  have keepsLeft (u v : Int) (safe : ¬ touchedByLane 0 y w u v) : read onRight u v = read b u v := by
    simp only [InkDecimal.read,rightInk]
    exact (frameL u v safe).trans (by simp [InkDecimal.read,same])
  have rightAvailable (u v : Int) (used : touchedByLane 2 y w u v) : read onRight u v = none := by
    have bounds := laneBounds _ _ _ _ _ used
    have away : ¬ touchedByLane 0 y w u v := by
      intro places
      have other := laneBounds _ _ _ _ _ places
      omega
    rw [keepsLeft _ _ away]
    exact above _ _ (by omega) (by omega)
  have oldBelow (u v : Int) (below : v < y+1) : read onRight u v = read b u v :=
    keepsLeft _ _ (fun written => by have := (laneBounds _ _ _ _ _ written).2.1; omega)
  obtain ⟨rightBoard,second,ranSecond,secondPos,baseR,numberR,frameR⟩ :=
    lane_runs (!adv) onRight 2 y w d right rightStart
      (fun i inside => by
        rw [oldBelow _ _ (by omega)]
        simpa [inside,sideX] using rows.bases true i (by omega))
      (fun i inside => by rw [oldBelow _ _ (by omega)]; exact rows.multiples true i inside)
      (by rw [oldBelow _ _ (by omega)]; exact rows.leftMargin true)
      rightAvailable
  obtain ⟨home,westward,movedWest,homeInk,homePos⟩ := walkBy_runs west 2 rightBoard
  obtain ⟨out,upward,movedNorth,outInk,outPos⟩ := walkBy_runs north 7 home
  have untouched (u v : Int) (leftSafe : ¬ touchedByLane 0 y w u v)
      (rightSafe : ¬ touchedByLane 2 y w u v) : read out u v = read b u v := by
    simp only [InkDecimal.read,outInk,homeInk]
    exact (frameR u v rightSafe).trans (keepsLeft u v leftSafe)
  have leftOnly (u v : Int) (aligned : u%4 = 0) : read out u v = read middle u v := by
    have away : ¬ touchedByLane 2 y w u v := by
      intro eq
      have := (laneBounds _ _ _ _ _ eq).2.2.2
      omega
    simpa [InkDecimal.read,outInk,homeInk,rightInk] using frameR u v away
  have rightOnly (u v : Int) : read out u v = read rightBoard u v := by simp [InkDecimal.read,outInk,homeInk]
  have readUpper (u v : Int) (east : -4 ≤ u) (aboveBoard : y+5 ≤ v) : read out u v = none := by
    rw [untouched _ _ (fun hit => by have := (laneBounds _ _ _ _ _ hit).2.2.1; omega)
      (fun hit => by have := (laneBounds _ _ _ _ _ hit).2.2.1; omega)]
    exact above _ _ east (by omega)
  have final : BandReady out (y+7) w a d (if adv then a+left else left) (if !adv then d+right else right) := by
    refine ⟨?_,⟨?_,?_,?_⟩,fun u v east high => readUpper u v east (by omega)⟩
    · simp [outPos,homePos,secondPos,shift]
    · intro side i within
      have atY : y+7-4 = y+3 := by omega
      rw [atY]
      by_cases inside : i < w
      · cases side
        · rw [leftOnly _ _ (by simp [columnX,sideX] <;> omega)]
          simpa [inside,sideX,columnX] using baseL i inside
        · rw [rightOnly]
          simpa [inside,sideX,columnX] using baseR i inside
      · have atEnd : i = w := by omega
        subst i
        rw [untouched _ _
          (fun hit => laneSentinel _ _ _ _ _ (.inl rfl) (.inr (by cases side <;> simp [columnX,sideX] <;> omega)) hit)
          (fun hit => by
            cases side
            · have eq := (laneBounds _ _ _ _ _ hit).2.2.2
              simp [sideX,columnX] at eq <;> omega
            · exact laneSentinel _ _ _ _ _ (.inl rfl) (.inr (Int.le_refl _)) hit)]
        rw [above (columnX (sideX side) w) (y+3) (by cases side <;> simp [sideX,columnX] <;> omega) (by omega)]
        simp
    · intro side i within
      have atY : y+7-3 = y+4 := by omega
      rw [atY]
      by_cases inside : i < w
      · cases side
        · rw [leftOnly _ _ (by simp [columnX,sideX] <;> omega)]
          simpa [inside,sideX,columnX] using numberL i inside
        · rw [rightOnly]
          simpa [inside,sideX,columnX] using numberR i inside
      · have atEnd : i = w := by omega
        subst i
        rw [untouched _ _
          (fun hit => laneSentinel _ _ _ _ _ (.inr rfl) (.inr (by cases side <;> simp [columnX,sideX] <;> omega)) hit)
          (fun hit => by
            cases side
            · have eq := (laneBounds _ _ _ _ _ hit).2.2.2
              simp [sideX,columnX] at eq <;> omega
            · exact laneSentinel _ _ _ _ _ (.inr rfl) (.inr (Int.le_refl _)) hit)]
        rw [above (columnX (sideX side) w) (y+4) (by cases side <;> simp [sideX,columnX] <;> omega) (by omega)]
        simp
    · intro side
      have atY : y+7-3 = y+4 := by omega
      rw [atY,untouched _ _
        (fun hit => laneSentinel _ _ _ _ _ (.inr rfl) (.inl (by cases side <;> decide)) hit)
        (fun hit => laneSentinel _ _ _ _ _ (.inr rfl) (.inl (by cases side <;> decide)) hit)]
      exact above _ _ (by cases side <;> decide) (by omega)
  suffices executed : ∃ acts, Runs (update adv) b (out,true) acts by
    obtain ⟨acts,ran⟩ := executed
    exact ⟨out,acts,ran,final⟩
  unfold update
  apply seq_step ⟨back,rewound⟩
  apply seq_step ⟨first,ranFirst⟩
  apply seq_step ⟨eastward,movedEast⟩
  apply seq_step ⟨second,ranSecond⟩
  apply seq_step ⟨westward,movedWest⟩
  apply seq_step (show ∃ acts, Runs (climb 7) home (out,true) acts from ⟨upward,climb_eq_walk 7 ▸ movedNorth⟩)
  exact no_moves _


/-- The comparison is the same shared column sweep as for fraction
cross-products. Only the equality seed is local to this worksheet. -/
theorem compareBand_runs {b : Board limits} {y : Int} {w a d left right : Nat}
    (ready : BandReady b y w a d left right) (leftFits : left < 10^w) (rightFits : right < 10^w) :
    ∃ out acts mark, Runs compareBand b (out,true) acts ∧ out.pos = (columnX 0 w,y) ∧
      read out (columnX 0 w) (y-2) = some (glyph (by decide) mark) ∧
      InkFractionOrder.decode mark = compare left right ∧ VisibleRows out y w a d left right ∧
      (∀ u v : Int, -4 ≤ u → y < v → read out u v = none) := by
  let seedBoard := write b order (digitGlyph 1)
  have seedBlank : sample b order = none := by
    simpa [sample,shift,ready.cursor,InkDecimal.read,Int.sub_eq_add_neg] using
      ready.clear 0 (y-2) (by omega) (by omega)
  have seedFill : fill compareSeed b = some seedBoard :=
    seed_probe (table := compareSeed) rfl rfl seedBlank
  have seedFrame (u v : Int) (safe : v ≠ y-2) :
      read seedBoard u v = read b u v := by
    simp [seedBoard,write,shift,ready.cursor,InkDecimal.read,Int.sub_eq_add_neg,show v ≠ y + -2 by omega]
  have leftRow (i : Nat) (within : i ≤ w) : read seedBoard (columnX 0 i) (y-3) =
      if i < w then some (digitGlyph (digitAt left i)) else none := by
    rw [seedFrame _ _ (by omega)]
    simpa [sideX,columnX] using ready.visible.multiples false i within
  have rightRow (i : Nat) (within : i < w) : read seedBoard (columnX 0 i+2) (y-3) =
      some (digitGlyph (digitAt right i)) := by
    rw [seedFrame _ _ (by omega)]
    simpa [sideX,columnX,within,Int.add_comm] using ready.visible.multiples true i (by omega)
  have emitted : read seedBoard 0 (y-2) = some (glyph (by decide) (1 : InkFractionOrder.OrderMark)) := by
    simp [seedBoard,write,shift,ready.cursor,InkDecimal.read,Int.sub_eq_add_neg]
    rfl
  have work (i : Nat) (_ : i < w) :
      read seedBoard (columnX 0 i) (y-1) = none ∧
      read seedBoard (columnX 0 i+1) (y-1) = none ∧
      read seedBoard (columnX 0 i+1) (y-2) = none ∧
      read seedBoard (columnX 0 (i+1)) (y-2) = none := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals simp [seedBoard,write,shift,ready.cursor,InkDecimal.read,columnX,Int.sub_eq_add_neg,
      ready.clear,show y + -2 ≤ y + -1 by omega,show 4*(i : Int)+1 ≠ 0 by omega,show 4*((i : Int)+1) ≠ 0 by omega]
    all_goals exact ready.clear _ _ (by unfold columnX <;> omega) (by omega)
  obtain ⟨out,acts,mark,ran,pos,written,result,unchanged⟩ :=
    InkFractionOrder.compareRows_to_sentinel seedBoard 0 y w left right ready.cursor leftRow rightRow emitted work
  obtain ⟨actions,executed⟩ := runs_then ⟨_,standalone_lookup_runs seedFill⟩ ⟨acts,ran⟩
  have frame (u v : Int) (away1 : v ≠ y-1) (away2 : v ≠ y-2) : read out u v = read b u v :=
    (unchanged u v away1 away2).trans (seedFrame u v away2)
  refine ⟨out,actions,mark,executed,pos,written,by simpa [Nat.mod_eq_of_lt leftFits,Nat.mod_eq_of_lt rightFits] using result,
    ⟨?_,?_,?_⟩,?_⟩
  · intro side i within
    rw [frame _ _ (by omega) (by omega)]
    exact ready.visible.bases side i within
  · intro side i within
    rw [frame _ _ (by omega) (by omega)]
    exact ready.visible.multiples side i within
  · intro side
    rw [frame _ _ (by omega) (by omega)]
    exact ready.visible.leftMargin side
  · intro u v east high
    rw [frame _ _ (by omega) (by omega)]
    exact ready.clear _ _ east (by omega)

private theorem mark_lt : ∀ m : InkFractionOrder.OrderMark,
    InkFractionOrder.decode m = .lt → m = 0 := by decide +kernel

private theorem mark_gt : ∀ m : InkFractionOrder.OrderMark,
    InkFractionOrder.decode m = .gt → m = 2 := by decide +kernel

private theorem mark_eq : ∀ m : InkFractionOrder.OrderMark,
    InkFractionOrder.decode m = .eq → m = 1 := by decide +kernel

private theorem orderView {b : Board limits} {x y : Int} {m : InkFractionOrder.OrderMark}
    (ha : b.pos = (x,y)) (hr : read b x (y-2) = some (glyph (by decide) m)) :
    sample b order = some (glyph (by decide) m) := by
  simpa [sample,shift,ha,InkDecimal.read,Int.sub_eq_add_neg] using hr

private theorem freshOrder {b : Board limits} {y : Int} {w a d left right : Nat}
    (ready : BandReady b y w a d left right) : sample b order = none := by
  simpa [sample,shift,ready.cursor,InkDecimal.read,Int.sub_eq_add_neg] using
    ready.clear 0 (y-2) (by omega) (by omega)

/-- One band advances precisely the lagging list. -/
theorem band_advances {b : Board limits} {y : Int} {w a d left right : Nat}
    (ready : BandReady b y w a d left right)
    (leftFits : left < 10^w) (rightFits : right < 10^w)
    (adv : Bool) (lagging : if adv then left < right else right < left) :
    ∃ out acts, Runs band b (out,true) acts ∧
      BandReady out (y+7) w a d (if adv then a+left else left) (if !adv then d+right else right) := by
  obtain ⟨mid,front,marker,compared,pos,ink,orderEq,rows,above⟩ := compareBand_runs ready leftFits rightFits
  obtain ⟨out,steps,updated,next⟩ := update_runs adv mid y w a d left right pos rows above
  have newOrder := freshOrder next
  have oldOrder := orderView pos ink
  let less : Sensor limits := .isGlyph order (digitGlyph 0)
  let greater : Sensor limits := .isGlyph order (digitGlyph 2)
  have futureLess : sees out less = false := by simp [less,sees,newOrder]
  have futureGreater : sees out greater = false := by simp [greater,sees,newOrder]
  suffices followed : ∃ actions, Runs
      (.sweep less (update true) (.sweep greater (update false) .stop)) mid (out,true) actions by
    obtain ⟨tail,ranTail⟩ := followed
    obtain ⟨acts,ran⟩ := runs_then ⟨front,compared⟩ ⟨tail,ranTail⟩
    exact ⟨out,acts,ran,next⟩
  cases adv
  · have strict : right < left := lagging
    have relation : compare left right = .gt := by
      rw [Nat.compare_eq_ite_lt]
      simp [show ¬ left < right by omega,show left ≠ right by omega,strict]
    have markTwo := mark_gt marker (orderEq.trans relation)
    have off : sees mid less = false := by simp [less,sees,oldOrder,markTwo] <;> decide
    have onMark : sees mid greater = true := by simp [greater,sees,oldOrder,markTwo]; rfl
    have thenGreater := repeat_step greater (update false) onMark ⟨steps,updated⟩
      (repeat_stop greater (update false) _ futureGreater)
    exact runs_then (repeat_stop less (update true) _ off) thenGreater
  · have strict : left < right := lagging
    have relation : compare left right = .lt := by
      rw [Nat.compare_eq_ite_lt]
      simp [strict]
    have markZero := mark_lt marker (orderEq.trans relation)
    have onMark : sees mid less = true := by simp [less,sees,oldOrder,markZero]; rfl
    have thenLess := repeat_step less (update true) onMark ⟨steps,updated⟩
      (repeat_stop less (update true) _ futureLess)
    exact runs_then thenLess (repeat_stop greater (update false) _ futureGreater)

/-- Equal lists halt at the right boundary with their actual written value. -/
theorem band_equal {b : Board limits} {y : Int} {w a d value : Nat}
    (ready : BandReady b y w a d value value) (valueFits : value < 10^w) :
    ∃ out acts, Runs band b (out,true) acts ∧ out.pos = (columnX 0 w,y) ∧
      read out (columnX 0 w) (y-2) = some (digitGlyph 1) ∧ VisibleRows out y w a d value value := by
  obtain ⟨out,front,marker,compared,pos,ink,orderEq,rows,_⟩ := compareBand_runs ready valueFits valueFits
  have markOne := mark_eq marker (by simpa using orderEq)
  let less : Sensor limits := .isGlyph order (digitGlyph 0)
  let greater : Sensor limits := .isGlyph order (digitGlyph 2)
  have oldOrder := orderView pos ink
  have offLess : sees out less = false := by simp [less,sees,oldOrder,markOne] <;> decide
  have offGreater : sees out greater = false := by simp [greater,sees,oldOrder,markOne] <;> decide
  obtain ⟨actions,ran⟩ := runs_then ⟨front,compared⟩
    (runs_then (repeat_stop less (update true) _ offLess)
      (repeat_stop greater (update false) _ offGreater))
  have same : glyph (by decide) (1 : InkFractionOrder.OrderMark) = digitGlyph 1 := by decide
  exact ⟨out,actions,ran,pos,by simpa [markOne,same] using ink,rows⟩

end Grade4.InkLcm
