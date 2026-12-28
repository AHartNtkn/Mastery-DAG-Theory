import InkLcmColumn
import InkDivideFrame

/-! A complete horizontal LCM lane pass. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkLcm
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (repeat_step repeat_stop walkBy_runs)
open InkMultiply (digitAt digitAt_zero digitAt_succ)

abbrev columnX (x : Int) (i : Nat) := x+4*(i : Int)
@[simp] theorem columnX_zero (x : Int) : columnX x 0 = x := by simp [columnX]

def laneWrites (x y : Int) (w : Nat) (u v : Int) : Prop :=
  ∃ i : Nat, i < w ∧ writtenByColumn (columnX x i) y u v

def scanColumns (adv : Bool) : Code limits :=
  .sweep (.occupied multiple) (if adv then addColumn else copyColumn) .stop

structure ScanReady (adv : Bool) (b : Board limits) (x y : Int) (w a d : Nat) (c : Carry) : Prop where
  cursor : b.pos = (x,y)
  baseRow : ∀ i : Nat, i < w → read b (columnX x i) (y-4) = some (digitGlyph (digitAt a i))
  digits : ∀ i : Nat, i ≤ w → read b (columnX x i) (y-3) =
    if i < w then some (digitGlyph (digitAt d i)) else none
  carry : adv = true → read b x (y+2) = some (carryGlyph c)
  fresh : ∀ u v, laneWrites x y w u v → read b u v = none

def nextValue (adv : Bool) (a d : Nat) (c : Carry) : Nat :=
  if adv then a+d+c.val else d

private theorem stepArithmetic (a d : Nat) (c : Carry) :
    let s := columnSum (pairSum (units a) (units d)) c
    lowDigit s = units (a+d+c.val) ∧
    a/10+d/10+(highCarry s).val = (a+d+c.val)/10 := by
  dsimp only
  constructor
  · apply Fin.ext
    simp [columnSum,pairSum,units,lowDigit,Nat.add_mod,Nat.mod_mod]
  · have aEq := Nat.mod_add_div a 10
    have dEq := Nat.mod_add_div d 10
    simp only [columnSum,pairSum,units,highCarry]
    omega

private theorem firstWrite (x y : Int) (w : Nat) (u v : Int)
    (target : writtenByColumn x y u v) : laneWrites x y (w+1) u v :=
  ⟨0,by omega,by simpa using target⟩

private theorem restWrite (x y : Int) (w : Nat) (u v : Int)
    (target : laneWrites (x+4) y w u v) : laneWrites x y (w+1) u v := by
  obtain ⟨i,inside,here⟩ := target
  refine ⟨i+1,by omega,?_⟩
  have next : columnX x (i+1) = columnX (x+4) i := by simp [columnX] <;> omega
  simpa only [next] using here

private theorem disjointWrite (x y : Int) (w : Nat) (u v : Int)
    (used : writtenByColumn x y u v) (later : laneWrites (x+4) y w u v) : False := by
  obtain ⟨i,_,here⟩ := later
  simp only [columnX, writtenByColumn, Prod.mk.injEq] at used here
  omega

private theorem guardCue (b : Board limits) (x y : Int) (cursor : b.pos = (x,y)) :
    sees b (.occupied multiple) = (read b x (y-3)).isSome := by
  simp [sees,sample,shift,cursor,InkDecimal.read,Int.sub_eq_add_neg]

/-- A lane scan computes the exact padded digits, with the genuine
least-significant-first carry recurrence. -/
theorem scanColumns_runs (adv : Bool) (b : Board limits) (x y : Int) (w a d : Nat) (c : Carry)
    (ready : ScanReady adv b x y w a d c) :
    ∃ out actions, Runs (scanColumns adv) b (out,true) actions ∧ out.pos = (columnX x w,y) ∧
      (∀ i : Nat, i < w → read out (columnX x i) (y+3) = some (digitGlyph (digitAt a i))) ∧
      (∀ i : Nat, i < w → read out (columnX x i) (y+4) = some (digitGlyph (digitAt (nextValue adv a d c) i))) ∧
      (∀ u v, ¬ laneWrites x y w u v → read out u v = read b u v) := by
  induction w generalizing b x a d c with
  | zero =>
    have blank : sees b (.occupied multiple) = false := by
      rw [guardCue b x y ready.cursor]
      simpa using ready.digits 0 (by omega)
    obtain ⟨actions,ran⟩ := repeat_stop (.occupied multiple) (if adv then addColumn else copyColumn) b blank
    exact ⟨b,actions,ran,by simpa using ready.cursor,by omega,by omega,fun _ _ _ => rfl⟩
  | succ w ih =>
    have firstBase := ready.baseRow 0 (by omega)
    have firstDigit := ready.digits 0 (by omega)
    have aCue : sample b base = some (digitGlyph (units a)) := by
      simpa [digitAt_zero,sample,shift,ready.cursor,InkDecimal.read,Int.sub_eq_add_neg] using firstBase
    have dCue : sample b multiple = some (digitGlyph (units d)) := by
      simpa [digitAt_zero,sample,shift,ready.cursor,InkDecimal.read,Int.sub_eq_add_neg] using firstDigit
    have cCue (yes : adv = true) : sample b carry = some (carryGlyph c) := by
      simpa [sample,shift,ready.cursor,InkDecimal.read] using ready.carry yes
    have fresh (o : Offset limits) (place : writtenByColumn x y (shift (x,y) o.val).1 (shift (x,y) o.val).2) :
        sample b o = none := by
      simpa [sample,ready.cursor,InkDecimal.read] using
        ready.fresh _ _ (firstWrite _ _ _ _ _ place)
    let s := columnSum (pairSum (units a) (units d)) c
    let next := if adv then highCarry s else c
    have arithmetic : nextValue adv (a/10) (d/10) next = nextValue adv a d c / 10 := by
      cases adv <;> simp [next,nextValue,s,(stepArithmetic a d c).2]
    have front : ∃ mid actions, Runs (if adv then addColumn else copyColumn) b (mid,true) actions ∧
        mid.pos = (x+4,y) ∧ read mid x (y+3) = some (digitGlyph (units a)) ∧
        read mid x (y+4) = some (digitGlyph (units (nextValue adv a d c))) ∧
        (adv = true → read mid (x+4) (y+2) = some (carryGlyph next)) ∧
        ∀ u v, ¬ writtenByColumn x y u v → read mid u v = read b u v := by
      cases mode : adv
      · obtain ⟨mid,actions,ran,pos,aRead,dRead,frame⟩ := copyColumn_runs b x y (units a) (units d)
          ready.cursor aCue dCue (fresh _ (.inr (.inr (.inr (.inl (by simp [shift]))))))
          (fresh _ (.inr (.inr (.inr (.inr (by simp [shift]))))))
        exact ⟨mid,actions,ran,pos,aRead,dRead,by intro impossible; contradiction,frame⟩
      · obtain ⟨mid,actions,ran,pos,aRead,dRead,cRead,frame⟩ := addColumn_runs b x y (units a) (units d) c
          ready.cursor aCue dCue (cCue mode) (fresh _ (.inl (by simp [shift])))
          (fresh _ (.inr (.inl (by simp [shift]))))
          (fresh _ (.inr (.inr (.inr (.inr (by simp [shift]))))))
          (fresh _ (.inr (.inr (.inl (by simp [shift])))))
          (fresh _ (.inr (.inr (.inr (.inl (by simp [shift]))))))
        refine ⟨mid,actions,ran,pos,aRead,?_,fun _ => ?_,frame⟩
        · simpa [nextValue,(stepArithmetic a d c).1] using dRead
        · simpa [next,mode,s] using cRead
    obtain ⟨mid,acts,ran,pos,based,digits,carried,frame⟩ := front
    have shiftIndex (i : Nat) : columnX (x+4) i = columnX x (i+1) := by simp [columnX] <;> omega
    have laterReady : ScanReady adv mid (x+4) y w (a/10) (d/10) next := by
      refine ⟨pos,?_,?_,carried,?_⟩
      · intro i inside
        rw [frame _ _ (by simp [columnX,writtenByColumn,Prod.mk.injEq]; omega),shiftIndex]
        simpa [digitAt_succ] using ready.baseRow (i+1) (by omega)
      · intro i within
        rw [frame _ _ (by simp [columnX,writtenByColumn,Prod.mk.injEq]; omega),shiftIndex]
        simpa [digitAt_succ,Nat.succ_lt_succ_iff] using ready.digits (i+1) (by omega)
      · intro u v nextWrite
        rw [frame _ _ (fun old => disjointWrite _ _ _ _ _ old nextWrite)]
        exact ready.fresh u v (restWrite _ _ _ _ _ nextWrite)
    obtain ⟨out,tail,scanned,last,newBase,newDigit,unchanged⟩ := ih mid (x+4) (a/10) (d/10) next laterReady
    have guard : sees b (.occupied multiple) = true := by simp [sees,dCue]
    obtain ⟨actions,run⟩ := repeat_step (.occupied multiple) (if adv then addColumn else copyColumn) guard
      ⟨acts,ran⟩ ⟨tail,scanned⟩
    refine ⟨out,actions,run,by rw [last,shiftIndex],?_,?_,?_⟩
    · intro i within
      cases i with
      | zero =>
        rw [columnX_zero]
        rw [unchanged x (y+3) (by rintro ⟨j,_,slot⟩; simp [columnX,writtenByColumn,Prod.mk.injEq] at slot; omega)]
        simpa [digitAt_zero] using based
      | succ j => simpa [digitAt_succ,shiftIndex] using newBase j (by omega)
    · intro i within
      cases i with
      | zero =>
        rw [columnX_zero]
        rw [unchanged x (y+4) (by rintro ⟨j,_,slot⟩; simp [columnX,writtenByColumn,Prod.mk.injEq] at slot; omega)]
        simpa [digitAt_zero] using digits
      | succ j => simpa [arithmetic,digitAt_succ,shiftIndex] using newDigit j (by omega)
    · intro u v untouched
      exact (unchanged _ _ (fun used => untouched (restWrite _ _ _ _ _ used))).trans
        (frame _ _ (fun used => untouched (firstWrite _ _ _ _ _ used)))


/-- Rewind only consults the visible previous multiple. -/
theorem retreat_runs (b : Board limits) (x y : Int) (w : Nat)
    (cursor : b.pos = (columnX x w,y))
    (leftBlank : read b (x-4) (y-3) = none)
    (occupied : ∀ i : Nat, i < w → (read b (columnX x i) (y-3)).isSome = true) :
    ∃ out actions, Runs retreat b (out,true) actions ∧ out.ink = b.ink ∧ out.pos = (x,y) := by
  let inv (i : Nat) (out : Board limits) :=
    out.ink = b.ink ∧ out.pos = (columnX x (w-i),y)
  let sensor : Sensor limits := .occupied (offset (-4) (-3))
  let motion := InkDivide.walkBy west 4
  have ready (i : Nat) (inside : i < w) (q : Board limits) (state : inv i q) :
      sees q sensor = true ∧ ∃ out acts, Runs motion q (out,true) acts ∧ inv (i+1) out := by
    have prev : columnX x (w-i)-4 = columnX x (w-i-1) := by simp [columnX]; omega
    have seen : sees q sensor = true := by
      simp only [sensor,sees,sample,shift,state.2,state.1]
      rw [← Int.sub_eq_add_neg,prev,← Int.sub_eq_add_neg]
      exact occupied _ (by omega)
    obtain ⟨out,acts,ran,ink,pose⟩ := walkBy_runs west 4 q
    refine ⟨seen,out,acts,ran,ink.trans state.1,?_⟩
    rw [pose,state.2]
    simp [shift,columnX]
    omega
  have stopped (q : Board limits) (state : inv w q) : sees q sensor = false := by
    simpa [sensor,sees,sample,shift,state.2,state.1,InkDecimal.read,columnX,Int.sub_eq_add_neg] using leftBlank
  obtain ⟨out,acts,ran,endState⟩ := sweep_runs sensor motion inv w ready stopped b
    ⟨rfl,by simpa using cursor⟩
  exact ⟨out,acts,ran,endState.1,by simpa using endState.2⟩

def touchedByLane (x y : Int) (w : Nat) (u v : Int) : Prop :=
  (u,v) = (x,y+2) ∨ laneWrites x y w u v

theorem seed_probe {b : Board limits} {table : Recollection limits} {d : Glyph limits}
    (one : table.items = [(d,[])]) (noInputs : table.inputs = [])
    (fresh : sample b table.target = none) :
    fill table b = some (write b table.target d) := by
  simp [fill, fresh, guard, bind, Option.bind, pure, unanimous, write,one,noInputs]

theorem lane_runs (adv : Bool) (b : Board limits) (x y : Int) (w a d : Nat)
    (cursor : b.pos = (x,y))
    (baseRow : ∀ i : Nat, i < w → read b (columnX x i) (y-4) = some (digitGlyph (digitAt a i)))
    (digits : ∀ i : Nat, i ≤ w → read b (columnX x i) (y-3) =
      if i < w then some (digitGlyph (digitAt d i)) else none)
    (leftBlank : read b (x-4) (y-3) = none)
    (available : ∀ u v, touchedByLane x y w u v → read b u v = none) :
    ∃ out actions, Runs (lane adv) b (out,true) actions ∧ out.pos = (x,y) ∧
      (∀ i : Nat, i < w → read out (columnX x i) (y+3) = some (digitGlyph (digitAt a i))) ∧
      (∀ i : Nat, i < w → read out (columnX x i) (y+4) = some (digitGlyph (digitAt (if adv then a+d else d) i))) ∧
      (∀ u v, ¬ touchedByLane x y w u v → read out u v = read b u v) := by
  let startCode : Code limits := if adv then .inferAt carrySeed .stop else .stop
  let startBoard := if adv then write b carry (carryGlyph 0) else b
  have startPose : startBoard.pos = (x,y) := by cases adv <;> exact cursor
  have frameStart (u v : Int) (elsewhere : (u,v) ≠ (x,y+2)) :
      read startBoard u v = read b u v := by
    cases adv <;> simp [startBoard,write,InkDecimal.read,cursor,shift,elsewhere]
  have seed : ∃ acts, Runs startCode b (startBoard,true) acts := by
    cases adv
    · exact ⟨[],⟨1,[],rfl⟩⟩
    · have fresh : sample b carry = none := by
        simpa [sample,shift,cursor,InkDecimal.read] using available x (y+2) (.inl rfl)
      exact ⟨_,standalone_lookup_runs (seed_probe (table := carrySeed) rfl rfl fresh)⟩
  have shape : lane adv = append startCode (append (scanColumns adv) retreat) := by
    cases adv <;> rfl
  have prepared : ScanReady adv startBoard x y w a d 0 := by
    refine ⟨startPose,?_,?_,?_,?_⟩
    · intro i inside
      rw [frameStart _ _ (by simp [Prod.mk.injEq]; omega)]
      exact baseRow i inside
    · intro i within
      rw [frameStart _ _ (by simp [Prod.mk.injEq]; omega)]
      exact digits i within
    · intro h
      simp [startBoard,h,write,InkDecimal.read,cursor,shift]
    · intro u v used
      obtain ⟨i,_,placed⟩ := used
      have distinct : (u,v) ≠ (x,y+2) := by
        simp [columnX,writtenByColumn,Prod.mk.injEq] at placed ⊢
        omega
      rw [frameStart _ _ distinct]
      exact available u v (.inr ⟨i,by assumption,placed⟩)
  obtain ⟨middle,front,ranMiddle,pos,copied,outDigits,frameMiddle⟩ :=
    scanColumns_runs adv startBoard x y w a d 0 prepared
  have preserved (u : Int) : read middle u (y-3) = read b u (y-3) := by
    rw [frameMiddle _ _ (by rintro ⟨i,_,placed⟩; simp [writtenByColumn,Prod.mk.injEq] at placed; omega),
      frameStart _ _ (by simp [Prod.mk.injEq]; omega)]
  obtain ⟨out,tail,ranTail,same,last⟩ := retreat_runs middle x y w pos
    (by rwa [preserved]) (fun i within => by rw [preserved,digits i (by omega)]; simp [within])
  obtain ⟨acts,ran⟩ := runs_then seed (runs_then ⟨front,ranMiddle⟩ ⟨tail,ranTail⟩)
  refine ⟨out,acts,shape ▸ ran,last,?_,?_,?_⟩
  · intro i within
    simpa [InkDecimal.read,same] using copied i within
  · intro i within
    have expr : nextValue adv a d 0 = (if adv then a+d else d) := by cases adv <;> simp [nextValue]
    simpa [InkDecimal.read,same,expr] using outDigits i within
  · intro u v safe
    change out.ink (u,v) = _
    rw [same]
    exact (frameMiddle u v (fun used => safe (.inr used))).trans
      (frameStart u v (fun e => safe (.inl e)))

end Grade4.InkLcm
