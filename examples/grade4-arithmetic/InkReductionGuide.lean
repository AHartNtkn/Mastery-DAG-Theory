import InkReductionLoader

/-! Trace a route alongside existing worksheet ink using only local probes. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs)

private abbrev token := digitGlyph 1

private def plant : Code limits :=
  .inferAt ⟨offset 0 0, [], by simp, by simp, by decide,
    [(token, [])], by decide, by simp⟩ .stop

private def senseNear (p : Offset limits) : Code limits :=
  .sweep (.occupied p) (append plant (walkBy east 2)) .stop

private def recover : Code limits :=
  .sweep (.occupied (offset (-2) 0)) (walkBy west 2) .stop

/-- Put a guide mark if any probed work cell is occupied. The clearance column
two places east of the work column makes each successful probe a one-shot move. -/
def markNearby (ports : List (Offset limits)) : Code limits :=
  ports.foldr (fun p next => append (senseNear p) next) recover

private theorem plant_runs (board : Board limits) (blank : sample board (offset 0 0) = none) :
    ∃ actions, Runs plant board (write board (offset 0 0) token,true) actions := by
  let table : Table limits :=
    ⟨offset 0 0, [], by simp, by simp, by decide, [(token, [])], by decide, by simp⟩
  have filled : fill table board = some (write board (offset 0 0) token) := by
    have ok : (guard True : Option Unit) = some () := rfl
    simp [fill, table, blank, unanimous, bind, Option.bind, pure, write, ok]
  exact ⟨[.lookup (offset 0 0) [] (sample (write board (offset 0 0) token) (offset 0 0))],
    ⟨2, [lookup table], by simp [plant, evaluate, table, filled, bind, Option.bind, pure]⟩⟩

/-- Probing a window writes one token if the window intersects the work column.
The cursor returns to its starting cell and all other ink is preserved. -/
theorem markNearby_runs (board : Board limits) (x y : Int) (ports : List (Offset limits))
    (sameColumn : ∀ p ∈ ports, p.val.1 = -4)
    (cursor : board.pos = (x,y))
    (blank : board.ink (x,y) = none)
    (clearance : ∀ v, y-4 ≤ v → v ≤ y+4 → board.ink (x-2,v) = none) :
    ∃ out actions, Runs (markNearby ports) board (out,true) actions ∧ out.pos = (x,y) ∧
      out.ink = if ports.any (fun p => (sample board p).isSome)
        then (write board (offset 0 0) token).ink else board.ink := by
  have firstBlank : sample board (offset 0 0) = none := by
    simpa [sample, shift, cursor] using blank
  let marked := write board (offset 0 0) token
  obtain ⟨aside, m, steps, asideInk, asidePos⟩ := walkBy_runs east 2 marked
  have side : aside.pos = (x+2,y) := by simp [asidePos, marked, write, cursor, shift]
  have writeAt (u v : Int) : marked.ink (u,v) =
      if (u,v) = (x,y) then some token else board.ink (u,v) := by
    simp [marked, write, cursor, shift]
  have emptyAhead (p : Offset limits) (horizontal : p.val.1 = -4) :
      sees aside (.occupied p) = false := by
    change (aside.ink (shift aside.pos p.val)).isSome = false
    rw [side, asideInk]
    have site : shift (x+2,y) p.val = (x-2,y+p.val.2) := by
      simp [shift, horizontal] <;> omega
    rw [site, writeAt, ite_eq_right (fun h => by have := congrArg Prod.fst h; simp at this; omega),
      clearance _ (by have b := p.property.2; change p.val.2.natAbs ≤ 4 at b; omega)
        (by have b := p.property.2; change p.val.2.natAbs ≤ 4 at b; omega)]
    rfl
  have recovery : ∃ out actions, Runs recover aside (out,true) actions ∧
      out.pos = (x,y) ∧ out.ink = marked.ink := by
    have signal : sees aside (.occupied (offset (-2) 0)) = true := by
      simp [sees, sample, side, asideInk, shift, show x+2+(-2)=x by omega, writeAt]
    obtain ⟨out, a, walked, ink, pos⟩ := walkBy_runs west 2 aside
    have endpoint : out.pos = (x,y) := by simp [pos, side, shift] <;> omega
    have off : sees out (.occupied (offset (-2) 0)) = false := by
      simp [sees, sample, endpoint, ink, asideInk, shift, show x+(-2)=x-2 by omega,
        writeAt, clearance y (by omega) (by omega), show x-2 ≠ x by omega]
    obtain ⟨b, last⟩ := InkDivide.repeat_stop (.occupied (offset (-2) 0)) (walkBy west 2) out off
    obtain ⟨actions, ran⟩ := InkDivide.repeat_step _ _ signal ⟨a, walked⟩ ⟨b, last⟩
    exact ⟨out, actions, ran, endpoint, ink.trans asideInk⟩
  have skipRemaining (remaining : List (Offset limits))
      (aligned : ∀ p ∈ remaining, p.val.1 = -4) :
      ∃ out actions, Runs (markNearby remaining) aside (out,true) actions ∧
        out.pos = (x,y) ∧ out.ink = marked.ink := by
    induction remaining with
    | nil => exact recovery
    | cons p ps ih =>
      obtain ⟨out, actions, ran, pos, ink⟩ := ih (fun q qMem => aligned q (List.mem_cons_of_mem p qMem))
      obtain ⟨a, noneRan⟩ := InkDivide.repeat_stop (.occupied p)
        (append plant (walkBy east 2)) aside (emptyAhead p (aligned p (by simp)))
      obtain ⟨work, total⟩ := runs_then ⟨a, noneRan⟩ ⟨actions, ran⟩
      exact ⟨out, work, total, pos, ink⟩
  induction ports with
  | nil =>
    have off : sees board (.occupied (offset (-2) 0)) = false := by
      simp [sees, sample, cursor, shift, show x+(-2)=x-2 by omega, clearance y (by omega) (by omega)]
    obtain ⟨actions, ran⟩ := InkDivide.repeat_stop _ (walkBy west 2) board off
    exact ⟨board, actions, ran, cursor, rfl⟩
  | cons p ps ih =>
    have aligned (q : Offset limits) (qMem : q ∈ ps) : q.val.1 = -4 :=
      sameColumn q (List.mem_cons_of_mem p qMem)
    cases hit : sees board (.occupied p) with
    | false =>
      obtain ⟨a, notSeen⟩ := InkDivide.repeat_stop _ (append plant (walkBy east 2)) board hit
      obtain ⟨out, b, later, pos, ink⟩ := ih aligned
      obtain ⟨actions, total⟩ := runs_then ⟨a, notSeen⟩ ⟨b, later⟩
      have missed : (sample board p).isSome = false := hit
      exact ⟨out, actions, total, pos, by simpa only [List.any_cons, missed, Bool.false_or] using ink⟩
    | true =>
      obtain ⟨out, b, suffix, pos, ink⟩ := skipRemaining ps aligned
      obtain ⟨a, planted⟩ := plant_runs board firstBlank
      obtain ⟨front, initial⟩ := runs_then ⟨a, planted⟩ ⟨m, steps⟩
      obtain ⟨rest, off⟩ := InkDivide.repeat_stop _ _ aside (emptyAhead p (sameColumn p (by simp)))
      obtain ⟨once, chosen⟩ := InkDivide.repeat_step _ _ hit ⟨front, initial⟩ ⟨rest, off⟩
      obtain ⟨actions, ran⟩ := runs_then ⟨once, chosen⟩ ⟨b, suffix⟩
      refine ⟨out, actions, ran, pos, ?_⟩
      have seen : (sample board p).isSome = true := hit
      simpa [seen] using ink

private def window : List (Offset limits) :=
  [offset (-4) (-4), offset (-4) (-3), offset (-4) (-2), offset (-4) (-1),
   offset (-4) 0, offset (-4) 1, offset (-4) 2, offset (-4) 3, offset (-4) 4]

/-- Walk north beside the actual written worksheet and leave a contiguous guide
along the route. Begin on an empty guide cell with work visible nearby. -/
def traceNorth : Code limits :=
  append (markNearby window)
    (.sweep (.occupied (offset 0 0)) (.move north (markNearby window)) .stop)

private theorem windowColumn (p : Offset limits) (mem : p ∈ window) : p.val.1 = -4 := by
  simp only [window, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h <;> subst p <;> rfl

/-- Trace the actual work as long as successive vertical windows contain ink.
The sole writes are the consecutive marks at the indicated side column. -/
theorem traceNorth_runs (board : Board limits) (x y : Int) (height : Nat)
    (cursor : board.pos = (x,y))
    (blank : ∀ v, y ≤ v → v ≤ y+(height : Int) → board.ink (x,v) = none)
    (clearance : ∀ v, y-4 ≤ v → v ≤ y+(height : Int)+4 → board.ink (x-2,v) = none)
    (near : ∀ n ≤ height,
      (window.any fun p => (board.ink (shift (x,y+(n : Int)) p.val)).isSome) =
        decide (n < height)) :
    ∃ out actions, Runs traceNorth board (out,true) actions ∧
      out.pos = (x,y+(height : Int)) ∧
      ∀ u v, out.ink (u,v) =
        if u = x ∧ y ≤ v ∧ v < y+(height : Int) then some token else board.ink (u,v) := by
  let invariant (n : Nat) (b : Board limits) : Prop :=
    b.pos = (x,y+(n : Int)) ∧ ∀ u v, b.ink (u,v) =
      if u = x ∧ y ≤ v ∧ v < y+(min (n+1) height : Nat) then some token else board.ink (u,v)
  have marked (n : Nat) (within : n ≤ height) (before : Board limits)
      (atCell : before.pos = (x,y+(n : Int)))
      (prev : ∀ u v, before.ink (u,v) =
        if u = x ∧ y ≤ v ∧ v < y+(n : Int) then some token else board.ink (u,v)) :
      ∃ out actions, Runs (markNearby window) before (out,true) actions ∧ invariant n out := by
    have blankNow : before.ink (x,y+(n : Int)) = none := by simp [prev, blank (y+(n : Int)) (by omega) (by omega)]
    have clearanceNow (v : Int) (lo : y+(n : Int)-4 ≤ v) (hi : v ≤ y+(n : Int)+4) :
        before.ink (x-2,v) = none := by
      simp [prev, clearance v (by omega) (by omega), show x-2 ≠ x by omega]
    obtain ⟨out, acts, ran, pos, ink⟩ :=
      markNearby_runs before x _ window windowColumn atCell blankNow clearanceNow
    have sensed : (window.any fun p => (sample before p).isSome) = decide (n < height) := by
      rw [← near n within]
      have each (p : Offset limits) (mem : p ∈ window) :
          (sample before p).isSome = (board.ink (shift (x,y+(n : Int)) p.val)).isSome := by
        change (before.ink (shift before.pos p.val)).isSome = _
        rw [atCell, show shift (x,y+(n : Int)) p.val = (x-4,y+(n : Int)+p.val.2) by
          simp [shift, windowColumn p mem, Int.sub_eq_add_neg]]
        rw [prev, ite_eq_right (by omega)]
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨p, mem, test⟩
        exact ⟨p, mem, (each p mem) ▸ test⟩
      · rintro ⟨p, mem, test⟩
        exact ⟨p, mem, (each p mem).symm ▸ test⟩
    refine ⟨out, acts, ran, pos, ?_⟩
    intro u v
    rw [ink, sensed]
    by_cases lt : n < height
    · simp only [lt, decide_true, ite_true, Nat.min_eq_left (show n+1 ≤ height by omega)]
      change (if (u,v) = shift before.pos (0,0) then some token else before.ink (u,v)) = _
      rw [atCell, prev]
      simp only [shift, Int.add_zero, Prod.mk.injEq]
      split <;> split <;> (first | rfl | omega | (split <;> first | rfl | omega))
    · have equal : n = height := by omega
      subst n
      simp [prev, Nat.min_eq_right (Nat.le_succ height)]
  have atFirst : board.pos = (x,y+(0 : Int)) := by simpa using cursor
  obtain ⟨seed, front, started, initial⟩ := marked 0 (Nat.zero_le _) board atFirst
    (fun u v => by rw [ite_eq_right (by omega)])
  have advance (n : Nat) (lt : n < height) (input : Board limits) (state : invariant n input) :
      sees input (.occupied (offset 0 0)) = true ∧
      ∃ out actions, Runs (.move north (markNearby window)) input (out,true) actions ∧ invariant (n+1) out := by
    have seen : sees input (.occupied (offset 0 0)) = true := by
      simp [sees, sample, state.1, shift, state.2, Nat.min_eq_left (show n+1 ≤ height by omega),
        show y ≤ y+(n : Int) by omega, show (n : Int) < (n : Int)+1 by omega]
    obtain ⟨next, front, moved, ink, pos⟩ := walkBy_runs north 1 input
    have endpoint : next.pos = (x,y+((n+1 : Nat) : Int)) := by simp [pos, state.1, shift] <;> omega
    obtain ⟨out, tail, rest, good⟩ := marked (n+1) (by omega) next endpoint
      (fun u v => by rw [ink, state.2, Nat.min_eq_left (by omega)])
    obtain ⟨actions, ran⟩ := runs_then ⟨front, moved⟩ ⟨tail, rest⟩
    exact ⟨seen, out, actions, ran, good⟩
  have stop (input : Board limits) (state : invariant height input) :
      sees input (.occupied (offset 0 0)) = false := by
    simp [sees, sample, shift, state.1, state.2, Nat.min_eq_right (Nat.le_succ height), blank (y+(height : Int)) (by omega) (by omega)]
  obtain ⟨out, tail, traced, pos, guide⟩ := sweep_runs _ _ invariant height advance stop seed initial
  obtain ⟨actions, ran⟩ := runs_then ⟨front, started⟩ ⟨tail, traced⟩
  exact ⟨out, actions, ran, pos, by simpa [Nat.min_eq_right (Nat.le_succ height)] using guide⟩

private theorem windowAt (dy : Int) (lo : -4 ≤ dy) (hi : dy ≤ 4) :
    ∃ p ∈ window, p.val = (-4,dy) := by
  have casesDy : dy = -4 ∨ dy = -3 ∨ dy = -2 ∨ dy = -1 ∨ dy = 0 ∨
      dy = 1 ∨ dy = 2 ∨ dy = 3 ∨ dy = 4 := by omega
  rcases casesDy with h | h | h | h | h | h | h | h | h <;> subst dy
  all_goals first
    | exact ⟨offset (-4) (-4), by simp [window], rfl⟩
    | exact ⟨offset (-4) (-3), by simp [window], rfl⟩
    | exact ⟨offset (-4) (-2), by simp [window], rfl⟩
    | exact ⟨offset (-4) (-1), by simp [window], rfl⟩
    | exact ⟨offset (-4) 0, by simp [window], rfl⟩
    | exact ⟨offset (-4) 1, by simp [window], rfl⟩
    | exact ⟨offset (-4) 2, by simp [window], rfl⟩
    | exact ⟨offset (-4) 3, by simp [window], rfl⟩
    | exact ⟨offset (-4) 4, by simp [window], rfl⟩

/-- The worksheet trail leads to five rows above its last occupied work row. -/
theorem traceNorth_from_coverage (board : Board limits) (x bottom top : Int)
    (height : bottom ≤ top) (cursor : board.pos = (x,bottom))
    (blank : ∀ v, bottom-1 ≤ v → v ≤ top+5 → board.ink (x,v) = none)
    (clearance : ∀ v, bottom-4 ≤ v → v ≤ top+9 → board.ink (x-2,v) = none)
    (covered : InkGcd.Covered board (x-4) bottom top)
    (topMark : (board.ink (x-4,top)).isSome)
    (upper : ∀ v, top < v → v ≤ top+9 → board.ink (x-4,v) = none) :
    ∃ out actions, Runs traceNorth board (out,true) actions ∧ out.pos = (x,top+5) ∧
      ∀ u v, out.ink (u,v) =
        if u = x ∧ bottom ≤ v ∧ v < top+5 then some token else board.ink (u,v) := by
  let span := (top+5-bottom).toNat
  have endpoint : bottom + (span : Int) = top+5 := by dsimp [span]; omega
  have near (n : Nat) (within : n ≤ span) :
      (window.any fun p => (board.ink (shift (x,bottom+(n : Int)) p.val)).isSome) =
        decide (n < span) := by
    by_cases shorter : n < span
    · have existsInk : ∃ v, bottom+(n : Int)-4 ≤ v ∧ v ≤ bottom+(n : Int)+4 ∧
          (board.ink (x-4,v)).isSome := by
        by_cases inWork : bottom+(n : Int) ≤ top
        · exact covered _ (by omega) inWork
        · exact ⟨top, by omega, by omega, topMark⟩
      obtain ⟨v, lo, hi, filled⟩ := existsInk
      obtain ⟨port, chosen, address⟩ := windowAt (v-(bottom+(n : Int))) (by omega) (by omega)
      have test : (board.ink (shift (x,bottom+(n : Int)) port.val)).isSome := by
        rw [address, show shift (x,bottom+(n : Int)) (-4,v-(bottom+(n : Int))) = (x-4,v) by
          simp [shift] <;> omega]
        exact filled
      exact (List.any_eq_true.mpr ⟨port, chosen, test⟩).trans (by simp [shorter])
    · have equal : n = span := by omega
      subst n
      simp only [Nat.lt_irrefl, decide_false, List.any_eq_false]
      intro port mem
      have col := windowColumn port mem
      have bound := port.property.2
      change port.val.2.natAbs ≤ 4 at bound
      rw [endpoint, show shift (x,top+5) port.val = (x-4,top+5+port.val.2) by
        simp [shift,col,Int.sub_eq_add_neg]]
      rw [upper _ (by omega) (by omega)]
      decide
  obtain ⟨out, acts, ran, whereAt, marked⟩ :=
    traceNorth_runs board x bottom span cursor
      (fun v lo hi => blank v (by omega) (by omega))
      (fun v lo hi => clearance v lo (by omega)) near
  exact ⟨out, acts, ran, by simpa [endpoint] using whereAt, by simpa [endpoint] using marked⟩

end Grade4.InkReduction
