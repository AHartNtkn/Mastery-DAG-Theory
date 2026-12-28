import InkSequence

/-! Replaying an execution beside unrelated ink. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Ink.Procedure

open Ink Ink.Procedure

variable {bound : Limits}

/-- The offset observed by an Ink sensor. -/
def sensorPort : Sensor bound → Offset bound
  | .occupied p => p
  | .isGlyph p _ => p

/-- Account for the cursor movement and the addresses of actual observations. -/
def observedAt (pos : Site) : Action bound → List Site
  | .move _ => []
  | .lookup target inputs _ => (target :: inputs).map (shift pos ·.val)
  | .require sensor _ | .sweepTest sensor _ => [shift pos (sensorPort sensor).val]
  | .sweepReturn _ => []

def afterAction (pos : Site) : Action bound → Site
  | .move step => shift pos step.val
  | _ => pos

def finalSite (pos : Site) (actions : List (Action bound)) : Site :=
  actions.foldl afterAction pos

/-- An execution accesses only the supplied workspace region. -/
def confines (region : Site → Prop) (pos : Site) : List (Action bound) → Prop
  | [] => True
  | step :: rest => (∀ p ∈ observedAt pos step, region p) ∧ confines region (afterAction pos step) rest

theorem confines_append (region : Site → Prop) (pos : Site) (a b : List (Action bound)) :
    confines region pos (a ++ b) ↔ confines region pos a ∧ confines region (finalSite pos a) b := by
  induction a generalizing pos with
  | nil => simp [confines,finalSite]
  | cons step rest ih => simp [confines,finalSite,ih,and_assoc]

theorem confines_mono {source target : Site → Prop} (inside : ∀ p, source p → target p)
    {pos : Site} {actions : List (Action bound)} (safe : confines source pos actions) :
    confines target pos actions := by
  induction actions generalizing pos with
  | nil => trivial
  | cons step rest ih =>
    exact ⟨fun p mem => inside p (safe.1 p mem), ih safe.2⟩

theorem confines_shift (east north : Int) (region : Site → Prop) (pos : Site)
    (actions : List (Action bound)) :
    confines region (shift pos (east,north)) actions ↔
      confines (fun p => region (shift p (east,north))) pos actions := by
  have commute (p d : Site) :
      shift (shift p (east,north)) d = shift (shift p d) (east,north) := by
    cases p
    cases d
    simp only [shift, Prod.mk.injEq]
    omega
  induction actions generalizing pos with
  | nil => rfl
  | cons step rest ih =>
    have observations :
        observedAt (shift pos (east,north)) step =
          (observedAt pos step).map (fun p => shift p (east,north)) := by
      cases step <;> simp only [observedAt, List.map_nil, List.map_cons, List.map_map, Function.comp_def, commute]
    have next : afterAction (shift pos (east,north)) step =
        shift (afterAction pos step) (east,north) := by
      cases step <;> simp [afterAction, commute]
    simp only [confines, observations, next, ih, and_congr_left_iff]
    intro _
    constructor
    · intro h p hp
      exact h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact h q hq

theorem confines_all (pos : Site) (actions : List (Action bound)) :
    confines (fun _ => True) pos actions := by
  induction actions generalizing pos with
  | nil => trivial
  | cons step rest ih => exact ⟨fun _ _ => trivial, ih (afterAction pos step)⟩

/-- Retain the reference computation on the region and the ambient worksheet elsewhere. -/
def overlay (region : Site → Prop) [DecidablePred region] (reference ambient : Board bound) : Board bound :=
  ⟨fun site => if region site then reference.ink site else ambient.ink site, reference.pos⟩

private theorem sensor_overlay (region : Site → Prop) [DecidablePred region]
    (reference ambient : Board bound) (sensor : Sensor bound)
    (inside : region (shift reference.pos (sensorPort sensor).val)) :
    sees (overlay region reference ambient) sensor = sees reference sensor := by
  cases sensor <;> simp_all [sees,sensorPort,sample,overlay]

private theorem fill_overlay (region : Site → Prop) [DecidablePred region]
    {reference ambient after : Board bound} {table : Recollection bound}
    (inside : ∀ p ∈ table.target :: table.inputs, region (shift reference.pos p.val))
    (filled : fill table reference = some after) :
    fill table (overlay region reference ambient) = some (overlay region after ambient) := by
  have same : ∀ p ∈ table.target :: table.inputs,
      sample (overlay region reference ambient) p = sample reference p := by
    intro p mem
    simp [sample,overlay,inside p mem]
  have rowSame (ports : List (Offset bound))
      (agree : ∀ p ∈ ports, sample (overlay region reference ambient) p = sample reference p) :
      ports.mapM (sample (overlay region reference ambient)) = ports.mapM (sample reference) := by
    induction ports with
    | nil => rfl
    | cons p ps ih =>
      rw [List.mapM_cons,List.mapM_cons,agree p (by simp)]
      simp [ih (fun q member => agree q (.tail _ member))]
  have rowEq := rowSame table.inputs (fun p mem => same p (.tail _ mem))
  unfold fill at filled ⊢
  rw [same _ (by simp), rowEq]
  cases blank : (sample reference table.target).isNone <;> simp [blank, bind, Option.bind, pure, guard] at filled ⊢
  rename_i failure
  cases cues : table.inputs.mapM (sample reference) <;> simp [cues] at filled ⊢
  rename_i observed
  cases inferred : unanimous ((table.items.filter fun row => observed == row.2).map Prod.fst) <;>
    simp [inferred] at filled ⊢
  rename_i glyph
  subst after
  simp only [overlay, Board.mk.injEq, and_true]
  funext site
  by_cases atTarget : site = shift reference.pos table.target.val
  · subst site
    simp [inside table.target (by simp)]
  · simp [atTarget]

/-- The labelled movements determine the final cursor. -/
theorem evaluate_finalSite {fuel : Nat} {code : Code bound} {input output : Board bound}
    {commit : Bool} {actions : List (Action bound)} {trace : SkillModel.Trace (Code bound)}
    (ran : evaluate fuel code input = some ((output,commit),actions,trace)) :
    finalSite input.pos actions = output.pos := by
  induction fuel generalizing code input output commit actions trace with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases code <;> rw [evaluate] at ran
    all_goals try split at ran
    all_goals simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
    · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      rfl
    · obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      simpa [finalSite,afterAction] using ih follow
    · obtain ⟨updated,written,⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have same : updated.pos = input.pos := by
        unfold fill at written
        simp only [bind, Option.bind_eq_some_iff, pure] at written
        obtain ⟨_,_,_,_,_,_,h⟩ := written
        cases h
        rfl
      simpa [finalSite,afterAction,same] using ih follow
    · obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      simpa [finalSite,afterAction] using ih follow
    · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      rfl
    · obtain ⟨⟨⟨middle,passed⟩,front,_⟩,tried,rest⟩ := ran
      have first := ih tried
      cases passed <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at rest
      · obtain ⟨result, identifies, ended⟩ := rest
        subst result
        obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ended
        simpa [finalSite,afterAction,List.foldl_append] using first
      · obtain ⟨⟨⟨_,_⟩,_,_⟩,tail,⟨rfl,rfl⟩,rfl,rfl⟩ := rest
        simpa [finalSite,afterAction,List.foldl_append, show List.foldl afterAction input.pos front = middle.pos from first] using ih tail
    · obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      simpa [finalSite,afterAction] using ih follow

/-- A confined reference run has the same cursor, decisions, and writes on an
ambient sheet that agrees on its workspace. -/
theorem evaluate_overlay (region : Site → Prop) [DecidablePred region]
    (ambient : Board bound) {fuel : Nat} {code : Code bound} {input output : Board bound}
    {commit : Bool} {actions : List (Action bound)} {trace : SkillModel.Trace (Code bound)}
    (ran : evaluate fuel code input = some ((output,commit),actions,trace))
    (within : confines region input.pos actions) :
    evaluate fuel code (overlay region input ambient) =
      some ((overlay region output ambient,commit),actions,trace) := by
  induction fuel generalizing code input output commit actions trace with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases code <;> rw [evaluate] at ran ⊢
    all_goals try split at ran
    all_goals simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
    · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      rfl
    · obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      rename_i step rest front account
      have next : { overlay region input ambient with pos := shift (overlay region input ambient).pos step.val } =
          overlay region { input with pos := shift input.pos step.val } ambient := rfl
      rw [next, ih follow within.2]
      rfl
    · rename_i table rest
      obtain ⟨updated,written,⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have inside (p : Offset bound) (mem : p ∈ table.target :: table.inputs) :
          region (shift input.pos p.val) := within.1 _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
      have same : updated.pos = input.pos := by
        unfold fill at written
        simp only [bind, Option.bind_eq_some_iff, pure] at written
        obtain ⟨_,_,_,_,_,_,h⟩ := written
        cases h
        rfl
      have insideTail := within.2
      simp only [afterAction, ← same] at insideTail
      have recorded : sample (overlay region updated ambient) table.target = sample updated table.target := by
        simp [sample,overlay,same,inside table.target (by simp)]
      simp [fill_overlay region (ambient := ambient) inside written, ih follow insideTail, recorded,
        bind, Option.bind, pure]
    · rename_i sensor rest observed
      obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have read := sensor_overlay region input ambient sensor (within.1 _ (by simp [observedAt]))
      simp [read, observed, ih follow within.2, bind, Option.bind, pure]
    · rename_i sensor rest observed
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have read := sensor_overlay region input ambient sensor (within.1 _ (by simp [observedAt]))
      simp [read, observed]
    · rename_i sensor body rest observed
      obtain ⟨⟨⟨middle,passed⟩,front,account⟩,tried,later⟩ := ran
      have bodyPos := evaluate_finalSite tried
      cases passed <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at later
      · obtain ⟨result, identifies, ended⟩ := later
        subst result
        obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ended
        have read := sensor_overlay region input ambient sensor (within.1 _ (by simp [observedAt]))
        have part := (confines_append region input.pos front _).mp within.2
        simp [read, observed, ih tried part.1, bind, Option.bind, pure]
      · obtain ⟨⟨⟨_,_⟩,tail,_⟩,following,⟨rfl,rfl⟩,rfl,rfl⟩ := later
        have read := sensor_overlay region input ambient sensor (within.1 _ (by simp [observedAt]))
        have part := (confines_append region input.pos front _).mp within.2
        have tailConfined : confines region middle.pos tail := by
          rw [← bodyPos]
          exact part.2.2
        simp [read, observed, ih tried part.1, ih following tailConfined, bind, Option.bind, pure]
    · rename_i sensor body rest observed
      obtain ⟨⟨⟨_,_⟩,_,_⟩,follow,⟨rfl,rfl⟩,rfl,rfl⟩ := ran
      have read := sensor_overlay region input ambient sensor (within.1 _ (by simp [observedAt]))
      simp [read, observed, ih follow within.2, bind, Option.bind, pure]

theorem replayConfined (region : Site → Prop) [DecidablePred region] (ambient : Board bound)
    {code : Code bound} {input output : Board bound} {commit : Bool} {actions : List (Action bound)}
    (ran : Runs code input (output,commit) actions)
    (within : confines region input.pos actions) :
    Runs code (overlay region input ambient) (overlay region output ambient,commit) actions := by
  obtain ⟨fuel,trace,ran⟩ := ran
  exact ⟨fuel,trace,evaluate_overlay region ambient ran within⟩

private theorem evaluate_stable {fuel extra : Nat} (enough : fuel ≤ extra)
    {code : Code bound} {input : Board bound} {output : Board bound × Bool}
    {actions : List (Action bound)} {trace : SkillModel.Trace (Code bound)}
    (ran : evaluate fuel code input = some (output,actions,trace)) :
    evaluate extra code input = some (output,actions,trace) := by
  induction fuel generalizing extra code input output actions trace with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases extra with
    | zero => omega
    | succ extra =>
      have stableChild := @ih extra (by omega)
      cases code <;> simp only [evaluate,bind,Option.bind,pure] at ran ⊢
      all_goals repeat' first
        | split at ran
        | simp only [reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at ran
        | contradiction
      all_goals grind

theorem runs_labelled_unique {code : Code bound} {input : Board bound}
    {first second : Board bound × Bool} {a b : List (Action bound)}
    (ranFirst : Runs code input first a) (ranSecond : Runs code input second b) :
    first = second ∧ a = b := by
  obtain ⟨f,t,ranFirst⟩ := ranFirst
  obtain ⟨g,u,ranSecond⟩ := ranSecond
  have left := evaluate_stable (Nat.le_max_left f g) ranFirst
  have right := evaluate_stable (Nat.le_max_right f g) ranSecond
  rw [left] at right
  exact ⟨congrArg (fun r => r.1) (Option.some.inj right),
    congrArg (fun r => r.2.1) (Option.some.inj right)⟩

/-- Observations bound all writes of a committing labelled run. -/
theorem confines_frame (region : Site → Prop) [DecidablePred region]
    {code : Code bound} {input output : Board bound} {actions : List (Action bound)}
    (ran : Runs code input (output,true) actions) (safe : confines region input.pos actions)
    (p : Site) (outside : ¬ region p) : output.ink p = input.ink p := by
  have replay := replayConfined region input ran safe
  have original : overlay region input input = input := by
    apply (Board.mk.injEq ..).mpr
    exact ⟨funext (fun q => by simp),rfl⟩
  rw [original] at replay
  have equal := congrArg Prod.fst (runs_labelled_unique ran replay).1
  have marks := congrArg (fun (board : Board bound) => board.ink p) equal
  simpa [overlay,outside] using marks

/-- Sequential composition joins the observed sites of both committing segments. -/
theorem confinedThen {region : Site → Prop} {first later : Code bound}
    {input middle output : Board bound} {a b : List (Action bound)}
    (front : Runs first input (middle,true) a) (back : Runs later middle (output,true) b)
    (frontSafe : confines region input.pos a) (backSafe : confines region middle.pos b) :
    Runs (Ink.Preparation.append first later) input (output,true) (a++b) ∧
      confines region input.pos (a++b) := by
  have arrives : finalSite input.pos a = middle.pos := by
    obtain ⟨_,_,checked⟩ := front
    exact evaluate_finalSite checked
  exact ⟨runs_append.mpr (.inr ⟨middle,a,b,front,back,rfl⟩),
    (confines_append region input.pos a b).mpr ⟨frontSafe,by rwa [arrives]⟩⟩

/-- A false final guard contributes its one observed address. -/
theorem confinedStop (region : Site → Prop) (sensor : Sensor bound) (body : Code bound)
    (input : Board bound) (off : sees input sensor = false)
    (within : region (shift input.pos (sensorPort sensor).val)) :
    ∃ actions, Runs (.sweep sensor body .stop) input (input,true) actions ∧ confines region input.pos actions := by
  exact ⟨[.sweepTest sensor false], ⟨2,[test sensor body],by simp [evaluate,off,bind,Option.bind,pure]⟩,
    ⟨fun p mem => by simpa [observedAt] using (show p = _ from List.mem_singleton.mp mem) ▸ within, trivial⟩⟩

/-- A confined committing body can be joined to a confined sweep continuation. -/
theorem confinedStep (region : Site → Prop) (sensor : Sensor bound) (body : Code bound)
    {input middle output : Board bound} {a b : List (Action bound)}
    (on : sees input sensor = true)
    (within : region (shift input.pos (sensorPort sensor).val))
    (ranBody : Runs body input (middle,true) a)
    (ranRest : Runs (.sweep sensor body .stop) middle (output,true) b)
    (bodySafe : confines region input.pos a) (restSafe : confines region middle.pos b) :
    ∃ actions, Runs (.sweep sensor body .stop) input (output,true) actions ∧ confines region input.pos actions := by
  obtain ⟨firstFuel,firstTrace,first⟩ := ranBody
  obtain ⟨restFuel,restTrace,later⟩ := ranRest
  have first' := evaluate_stable (Nat.le_max_left firstFuel restFuel) first
  have later' := evaluate_stable (Nat.le_max_right firstFuel restFuel) later
  have pos := evaluate_finalSite first
  refine ⟨.sweepTest sensor true :: (a ++ .sweepReturn true :: b),
    ⟨max firstFuel restFuel+1,test sensor body :: (inside sensor body firstTrace ++ resumeAt sensor body :: restTrace),by simp [evaluate,on,first',later',bind,Option.bind,pure]⟩, ?_⟩
  refine ⟨?_,(confines_append region _ _ _).mpr ⟨bodySafe,?_⟩⟩
  · intro p member
    have eq : p = shift input.pos (sensorPort sensor).val := List.mem_singleton.mp member
    exact eq.symm ▸ within
  · change confines region (finalSite input.pos a) (.sweepReturn true :: b)
    rw [pos]
    exact ⟨fun p mem => by simp [observedAt] at mem,restSafe⟩

/-- A sweep with local body footprints has a confined complete execution. -/
theorem confinedSweep (region : Site → Prop) (sensor : Sensor bound) (body : Code bound)
    (state : Nat → Board bound → Prop) (count : Nat)
    (guardPort : ∀ i ≤ count, ∀ board, state i board →
      region (shift board.pos (sensorPort sensor).val))
    (step : ∀ i < count, ∀ board, state i board →
      sees board sensor = true ∧ ∃ out actions, Runs body board (out,true) actions ∧
        confines region board.pos actions ∧ state (i+1) out)
    (stop : ∀ board, state count board → sees board sensor = false)
    (input : Board bound) (start : state 0 input) :
    ∃ output actions, Runs (.sweep sensor body .stop) input (output,true) actions ∧
      confines region input.pos actions ∧ state count output := by
  have go (left : Nat) :
      ∀ i board, i+left=count → state i board →
        ∃ output actions, Runs (.sweep sensor body .stop) board (output,true) actions ∧
          confines region board.pos actions ∧ state count output := by
    induction left with
    | zero =>
      intro i board eq ready
      simp only [Nat.add_zero] at eq
      subst i
      obtain ⟨acts,ran,safe⟩ := confinedStop region sensor body board (stop board ready)
        (guardPort count (Nat.le_refl _) board ready)
      exact ⟨board,acts,ran,safe,ready⟩
    | succ left ih =>
      intro i board eq ready
      obtain ⟨on,next,acts,ran,safe,nextState⟩ := step i (by omega) board ready
      obtain ⟨out,tail,rest,restSafe,final⟩ := ih (i+1) next (by omega) nextState
      obtain ⟨combined,ran,safe⟩ := confinedStep region sensor body on
        (guardPort i (by omega) board ready) ran rest safe restSafe
      exact ⟨out,combined,ran,safe,final⟩
  exact go count 0 input (by simp) start

/-- In a straight-line block, port addresses depend only on the instruction
positions. A sweep requires a separate footprint proof along its actual path. -/
def straightPorts (pos : Site) : Code bound → Option (List Site)
  | .stop => some []
  | .move step rest => straightPorts (shift pos step.val) rest
  | .inferAt table rest =>
      (straightPorts pos rest).map fun sites =>
        (table.target :: table.inputs).map (shift pos ·.val) ++ sites
  | .require sensor rest =>
      (straightPorts pos rest).map fun sites => shift pos (sensorPort sensor).val :: sites
  | .sweep _ _ _ => none

/-- The addresses in a straight block bound all of its actual observations. -/
theorem straightConfines {region : Site → Prop} {code : Code bound} {input output : Board bound}
    {actions : List (Action bound)} {commit : Bool} {sites : List Site}
    (computed : straightPorts input.pos code = some sites)
    (regionSafe : ∀ s ∈ sites, region s)
    (ran : Runs code input (output,commit) actions) :
    confines region input.pos actions := by
  obtain ⟨fuel,trace,ran⟩ := ran
  induction fuel generalizing code input output commit actions trace sites with
  | zero => simp [evaluate] at ran
  | succ fuel ih =>
    cases code <;> rw [evaluate] at ran
    all_goals try split at ran
    all_goals simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    · obtain ⟨_,rfl,_⟩ := ran
      trivial
    · rename_i step rest
      obtain ⟨⟨⟨_,_⟩,_,_⟩,later,_,rfl,_⟩ := ran
      exact ⟨fun s h => by simp [observedAt] at h,
        ih (code := rest) (input := {input with pos := shift input.pos step.val})
          computed regionSafe _ later⟩
    · rename_i table rest
      obtain ⟨updated,written,⟨⟨_,_⟩,_,_⟩,later,_,rfl,_⟩ := ran
      have same : updated.pos = input.pos := by
        unfold fill at written
        simp only [bind,Option.bind_eq_some_iff,pure] at written
        obtain ⟨_,_,_,_,_,_,h⟩ := written
        cases h
        rfl
      simp only [straightPorts,Option.map_eq_some_iff] at computed
      obtain ⟨tail,tailEq,rfl⟩ := computed
      refine ⟨fun s h => regionSafe s (List.mem_append_left _ h), ?_⟩
      have safe := ih (code := rest) (input := updated) (by simpa [same] using tailEq)
        (fun s h => regionSafe s (List.mem_append_right _ h)) _ later
      simpa [afterAction,same] using safe
    · obtain ⟨⟨⟨_,_⟩,_,_⟩,later,_,rfl,_⟩ := ran
      simp only [straightPorts,Option.map_eq_some_iff] at computed
      obtain ⟨tail,tailEq,rfl⟩ := computed
      exact ⟨fun s h => regionSafe s (by have eq := List.mem_singleton.mp h; simp [eq]),
        ih tailEq (fun s h => regionSafe s (.tail _ h)) _ later⟩
    · obtain ⟨_,rfl,_⟩ := ran
      simp only [straightPorts,Option.map_eq_some_iff] at computed
      obtain ⟨tail,_,rfl⟩ := computed
      exact ⟨fun s h => regionSafe s (by have eq := List.mem_singleton.mp h; simp [eq]),trivial⟩
    · simp [straightPorts] at computed
    · simp [straightPorts] at computed

end Ink.Procedure
