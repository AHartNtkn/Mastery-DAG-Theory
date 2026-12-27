import SkillModel

/-! Local inference and scoped sweeps on an oriented integer grid. -/

set_option autoImplicit false

namespace Ink

open SkillModel

/-- A site on the oriented integer grid. -/
abbrev Site := Int × Int

/-- Bounds on the glyph alphabet, local window, table arity, and row count. -/
structure Limits where
  glyphs : Nat
  radius : Nat
  arity : Nat
  rows : Nat

variable {limits : Limits}

/-- A glyph within the fixed alphabet. -/
abbrev Glyph (limits : Limits) := Fin limits.glyphs

/-- A site relative to the cursor within the square local window. -/
abbrev Offset (limits : Limits) :=
  {offset : Site // offset.1.natAbs ≤ limits.radius ∧ offset.2.natAbs ≤ limits.radius}

/-- The visible ink and the current cursor position. -/
structure Board (limits : Limits) where
  ink : Site → Option (Glyph limits)
  pos : Site

/-- Translate a site by a relative offset. -/
def shift (site offset : Site) : Site := (site.1 + offset.1, site.2 + offset.2)

/-- Read the ink at an offset from the cursor. -/
def sample (board : Board limits) (offset : Offset limits) : Option (Glyph limits) :=
  board.ink (shift board.pos offset.val)

/-- A bounded, canonical local relation with a designated target column. -/
structure Table (limits : Limits) where
  target : Offset limits
  inputs : List (Offset limits)
  ordered : inputs.Pairwise (fun first second =>
    first.val.1 < second.val.1 ∨ (first.val.1 = second.val.1 ∧ first.val.2 < second.val.2))
  distinct : (target :: inputs).Nodup
  small : inputs.length + 1 ≤ limits.arity
  rows : List (Glyph limits × List (Glyph limits))
  bounded : rows.length ≤ limits.rows
  proper : rows.Pairwise (fun first second => (first.1 :: first.2) < (second.1 :: second.2)) ∧
    ∀ row ∈ rows, row.2.length = inputs.length

/-- A nonempty list proposes a result only when all its entries agree. -/
def unanimous {Value : Type} [DecidableEq Value] : List Value → Option Value
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

/-- Fill a fresh target when the supported rows unanimously determine its glyph. -/
def fill (table : Table limits) (board : Board limits) : Option (Board limits) := do
  guard (sample board table.target).isNone
  let samples ← table.inputs.mapM (sample board)
  let support := table.rows.filter fun row => samples == row.2
  let glyph ← unanimous (support.map Prod.fst)
  let target := shift board.pos table.target.val
  return { board with ink := fun site => if site = target then some glyph else board.ink site }

/-- One compass step of Manhattan length one. -/
abbrev UnitStep := {step : Site // step.1.natAbs + step.2.natAbs = 1}

/-- A local test for occupancy or a specific glyph. -/
inductive Sensor (limits : Limits) where
  | occupied (offset : Offset limits)
  | isGlyph (offset : Offset limits) (glyph : Glyph limits)

/-- Evaluate a sensor at the current cursor. -/
def sees (board : Board limits) : Sensor limits → Bool
  | .occupied offset => (sample board offset).isSome
  | .isGlyph offset glyph => sample board offset == some glyph

/-- A block of movement, local inference, and guarded body calls. -/
inductive Code (limits : Limits) where
  | stop
  | move (step : UnitStep) (rest : Code limits)
  | inferAt (table : Table limits) (rest : Code limits)
  | require (sensor : Sensor limits) (rest : Code limits)
  | sweep (sensor : Sensor limits) (body rest : Code limits)

/-- An accounting interval keyed by a local instruction. -/
abbrev Event (limits : Limits) := Moment (Code limits)

/-- Movement takes one tick with no binding or held slot. -/
def walk : Event limits := ⟨1, none, 0, [], 0⟩

/-- Inference samples the ports, recognizes a complete cue, and deposits the resulting glyph. -/
def lookup (table : Table limits) : Event limits :=
  let ports := table.inputs.length + 1
  let key := Code.inferAt table .stop
  ⟨ports + 1, some key, ports, [[key]], 1⟩

/-- A requirement samples and tests one site without writing. -/
def probe (sensor : Sensor limits) : Event limits :=
  let key := Code.require sensor .stop
  ⟨2, some key, 1, [[key]], 0⟩

/-- A guard samples and dispatches while holding the sampled status. -/
def test (sensor : Sensor limits) (body : Code limits) : Event limits :=
  let key := Code.sweep sensor body .stop
  ⟨2, some key, 1, [[key]], 0⟩

/-- A body runs with its caller's return slot and guard binding still live. -/
def inside (sensor : Sensor limits) (body : Code limits) (trace : Trace (Code limits)) :
    Trace (Code limits) :=
  suspend 1 [Code.sweep sensor body .stop] trace

/-- Returning takes one tick and retains the guard binding through the transfer. -/
def resumeAt (sensor : Sensor limits) (body : Code limits) : Event limits :=
  ⟨1, none, 1, [[Code.sweep sensor body .stop]], 0⟩

/-- The written outline visits each body once and accounts for its suspended caller. -/
def outline : Code limits → Trace (Code limits)
  | .stop => []
  | .move _ rest => walk :: outline rest
  | .inferAt table rest => lookup table :: outline rest
  | .require sensor rest => probe sensor :: outline rest
  | .sweep sensor body rest =>
    test sensor body :: (inside sensor body (outline body) ++ resumeAt sensor body :: outline rest)

/-- Evaluate with a recursion-depth budget, retesting sweeps at the returned cursor. -/
def eval : Nat → Code limits → Board limits → Option ((Board limits × Bool) × Trace (Code limits))
  | 0, _, _ => none
  | _ + 1, .stop, board => some ((board, true), [])
  | fuel + 1, .move step rest, board => do
    let (output, trace) ← eval fuel rest { board with pos := shift board.pos step.val }
    return (output, walk :: trace)
  | fuel + 1, .inferAt table rest, board => do
    let updated ← fill table board
    let (output, trace) ← eval fuel rest updated
    return (output, lookup table :: trace)
  | fuel + 1, .require sensor rest, board => do
    if sees board sensor then
      let (output, trace) ← eval fuel rest board
      return (output, probe sensor :: trace)
    else
      return ((board, false), [probe sensor])
  | fuel + 1, .sweep sensor body rest, board => do
    if sees board sensor then
      let (returned, bodyTrace) ← eval fuel body board
      let (output, trace) ← if returned.2 then eval fuel (.sweep sensor body rest) returned.1
        else some (returned, [])
      return (output, test sensor body :: (inside sensor body bodyTrace ++ resumeAt sensor body :: trace))
    else
      let (output, trace) ← eval fuel rest board
      return (output, test sensor body :: trace)

/-- An output glyph and its complete input tuple. -/
abbrev Row (limits : Limits) := Glyph limits × List (Glyph limits)

/-- The raw description size of an unfamiliar instruction key. -/
def descriptionSize : Code limits → Nat
  | .inferAt table .stop => max 1 table.rows.length
  | _ => 1

open Classical in
/-- An automatic key has zero deliberate demand. Other keys pay their raw description size. -/
noncomputable def demand (known : Code limits → Prop) (key : Code limits) : Nat :=
  if known key then 0 else descriptionSize key

/-- An unfamiliar key has its full raw demand. -/
theorem demand_unfamiliar (known : Code limits → Prop) (key : Code limits)
    (unfamiliar : ¬ known key) : demand known key = descriptionSize key := by
  simp [demand, unfamiliar]

/-- Every automatic key has zero demand. -/
theorem demand_automatic (known : Code limits → Prop) (key : Code limits) (witness : known key) :
    demand known key = 0 := by
  simp [demand, witness]

/-- Exactly the automatic keys have zero demand. -/
theorem demand_zero_iff (known : Code limits → Prop) (key : Code limits) :
    demand known key = 0 ↔ known key := by
  classical
  have positive : 0 < descriptionSize key := by
    cases key with
    | inferAt table rest => cases rest <;> simp [descriptionSize] <;> omega
    | _ => simp [descriptionSize]
  constructor
  · intro zero
    by_cases automatic : known key
    · exact automatic
    · rw [demand_unfamiliar known key automatic] at zero
      omega
  · exact demand_automatic known key

/-- Additional automatic keys cannot increase demand. -/
theorem demand_antitone {known later : Code limits → Prop}
    (grow : ∀ key, known key → later key) (key : Code limits) :
    demand later key ≤ demand known key := by
  classical
  by_cases automatic : later key
  · simp [demand, automatic]
  · have unfamiliar : ¬ known key := fun prior => automatic (grow key prior)
    simp [demand, automatic, unfamiliar]

/-- The computation exposes successful executions at any sufficient depth budget. -/
noncomputable def machine (limits : Limits) : Computation (Board limits) (Code limits) (Code limits) where
  demand := demand
  antitone := demand_antitone
  automatic := demand_automatic
  outline := outline
  run := fun code input output trace => ∃ fuel, eval fuel code input = some (output, trace)

/-- Increasing the recursion-depth budget preserves every successful result and trace. -/
theorem eval_stable {fuel extra : Nat} (enough : fuel ≤ extra)
    {code : Code limits} {input : Board limits} {output : Board limits × Bool} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some (output, trace)) :
    eval extra code input = some (output, trace) := by
  induction fuel generalizing extra code input output trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases extra with
    | zero => omega
    | succ extra =>
      have stableChild := @ih extra (by omega)
      cases code <;> simp only [eval, bind, Option.bind, pure] at ran ⊢
      all_goals repeat' first
        | split at ran
        | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
        | contradiction
      all_goals grind

/-- Every interval of a successful evaluation occurs in the program's written outline. -/
theorem eval_included {fuel : Nat} {code : Code limits}
    {input : Board limits} {output : Board limits × Bool} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some (output, trace)) :
    ∀ moment ∈ trace, moment ∈ outline code := by
  induction fuel generalizing code input output trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases code <;> simp only [eval, bind, Option.bind, pure] at ran
    all_goals repeat' first
      | split at ran
      | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
      | contradiction
    all_goals grind [outline, inside, suspend]

/-- Existing glyphs persist and exactly the counted fresh sites change. -/
def Writes (input output : Board limits) (count : Nat) : Prop :=
  (∀ site glyph, input.ink site = some glyph → output.ink site = some glyph) ∧
  ∃ fresh : List Site, fresh.Nodup ∧ fresh.length = count ∧
    (∀ site ∈ fresh, input.ink site = none ∧ (output.ink site).isSome) ∧
    (∀ site, output.ink site ≠ input.ink site ↔ site ∈ fresh)

private theorem unchanged (board : Board limits) : Writes board board 0 :=
  ⟨fun _ _ present => present, [], by simp⟩

private theorem writes_trans {input middle output : Board limits} {firstCount secondCount : Nat}
    (first : Writes input middle firstCount) (second : Writes middle output secondCount) :
    Writes input output (firstCount + secondCount) := by
  obtain ⟨keepFirst, firstSites, distinctFirst, lengthFirst, freshFirst, changedFirst⟩ := first
  obtain ⟨keepSecond, secondSites, distinctSecond, lengthSecond, freshSecond, changedSecond⟩ := second
  refine ⟨fun site glyph present => keepSecond site glyph (keepFirst site glyph present),
    firstSites ++ secondSites, List.nodup_append.mpr ⟨distinctFirst, distinctSecond, ?_⟩,
    by simp [lengthFirst, lengthSecond], ?_, ?_⟩
  · rintro site earlier _ later rfl
    have placed := (freshFirst site earlier).2
    simp [(freshSecond site later).1] at placed
  · intro site member
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨blank, placed⟩ := freshFirst site earlier
      obtain ⟨glyph, written⟩ := Option.isSome_iff_exists.mp placed
      exact ⟨blank, by simp [keepSecond site glyph written]⟩
    · obtain ⟨blank, placed⟩ := freshSecond site later
      refine ⟨?_, placed⟩
      cases previous : input.ink site with
      | none => rfl
      | some glyph => simp [keepFirst site glyph previous] at blank
  · intro site
    rw [List.mem_append, ← changedFirst, ← changedSecond]
    cases previous : input.ink site with
    | some glyph => simp [keepFirst site glyph previous, keepSecond site glyph (keepFirst site glyph previous)]
    | none =>
      cases during : middle.ink site with
      | none => simp
      | some glyph => simp [keepSecond site glyph during]

private theorem fill_writes {table : Table limits} {input output : Board limits}
    (filled : fill table input = some output) : Writes input output 1 := by
  simp only [fill, guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at filled
  obtain ⟨_, blank, _, _, glyph, _, rfl⟩ := filled
  let target := shift input.pos table.target.val
  have empty : input.ink target = none := by
    split at blank
    · simpa [sample, target] using ‹(sample input table.target).isNone = true›
    · contradiction
  refine ⟨?_, [target], by simp, rfl, ?_, ?_⟩
  · intro site previous present
    have away : site ≠ target := by grind
    simp [target] at away
    simp [away, present]
  · simp [target] at empty ⊢
    exact empty
  · intro site
    by_cases same : site = target
    · subst site
      simp [target] at empty ⊢
      simp [empty]
    · simp [target] at same
      simp [same, target]

/-- Every completed evaluation, including a decline, charges exactly its fresh ink. -/
theorem eval_marks {fuel : Nat} {code : Code limits} {input output : Board limits}
    {commit : Bool} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some ((output, commit), trace)) :
    Writes input output (trace.map Moment.marks).sum := by
  induction fuel generalizing code input output commit trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases code <;> rw [eval] at ran
    all_goals try split at ran
    all_goals simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
      exact unchanged _
    · obtain ⟨⟨⟨_, _⟩, _⟩, child, ⟨rfl, rfl⟩, rfl⟩ := ran
      simpa [walk, Writes] using ih child
    · obtain ⟨_, filled, ⟨⟨_, _⟩, _⟩, child, ⟨rfl, rfl⟩, rfl⟩ := ran
      exact writes_trans (fill_writes filled) (ih child)
    · obtain ⟨⟨⟨_, _⟩, _⟩, child, ⟨rfl, rfl⟩, rfl⟩ := ran
      simpa [probe] using ih child
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
      exact unchanged _
    · obtain ⟨⟨⟨returned, accepted⟩, bodyTrace⟩, child, continued⟩ := ran
      have first := ih child
      cases accepted <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at continued
      · obtain ⟨⟨⟨_, _⟩, _⟩, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := continued
        simpa [test, resumeAt, inside, suspend, List.sum_append, Function.comp_def] using first
      · obtain ⟨⟨⟨_, _⟩, _⟩, later, ⟨rfl, rfl⟩, rfl⟩ := continued
        simpa [test, resumeAt, inside, suspend, List.sum_append, Function.comp_def] using
          writes_trans first (ih later)
    · obtain ⟨⟨⟨_, _⟩, _⟩, child, ⟨rfl, rfl⟩, rfl⟩ := ran
      simpa [test] using ih child

/-- Every outlined interval with a direct binding charges a positive number of ticks. -/
theorem outline_positive_ticks (code : Code limits) (moment : Event limits)
    (member : moment ∈ outline code) (direct : moment.direct.isSome) : moment.ticks > 0 := by
  induction code generalizing moment with
  | stop => simp [outline] at member
  | move step rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [walk] at direct
    · exact ih moment inRest direct
  | inferAt table rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [lookup]
    · exact ih moment inRest direct
  | require sensor rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [probe]
    · exact ih moment inRest direct
  | sweep sensor body rest bodyIH restIH =>
    rcases List.mem_cons.mp member with rfl | afterTest
    · simp [test]
    · rcases List.mem_append.mp afterTest with inBody | afterBody
      · obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp inBody
        exact bodyIH child childMember direct
      · rcases List.mem_cons.mp afterBody with rfl | inRest
        · simp [resumeAt] at direct
        · exact restIH moment inRest direct

/-- Successful ink executions satisfy determinism, accounting, and positive ticks. -/
theorem lawful (limits : Limits) : Lawful (machine limits) where
  unique := by
    rintro code input output trace otherOutput otherTrace ⟨fuel, ran⟩ ⟨otherFuel, otherRan⟩
    have same := (eval_stable (Nat.le_max_left fuel otherFuel) ran).symm.trans
      (eval_stable (Nat.le_max_right fuel otherFuel) otherRan)
    exact Prod.mk.inj (Option.some.inj same)
  paid := by
    rintro code input output trace ⟨fuel, ran⟩
    cases fuel with
    | zero => simp [eval] at ran
    | succ fuel =>
      cases code <;> simp only [eval, bind, Option.bind, pure] at ran
      all_goals repeat' first
        | split at ran
        | simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ran
        | contradiction
      all_goals rcases ran with ⟨_, rfl⟩ <;> try exact ⟨_, List.mem_cons_self, Nat.zero_lt_succ _⟩
      grind
  accounted := by
    rintro code input output trace ⟨fuel, ran⟩
    exact eval_included ran
  positive_ticks := outline_positive_ticks

/-- Studying one inference charges its ports, deliberate demand and one mark. -/
theorem tableStudy (table : Table limits) (mastered : MasteryState (Code limits)) (prices : Weights) :
    let ports := table.inputs.length + 1
    let units := demand (easy (machine limits) mastered) (.inferAt table .stop)
    study (machine limits) prices mastered (.inferAt table .stop) =
      ⟨prices.tick * (ports + 1) + prices.bind * units, prices.slot * ports + prices.focus * units, 1⟩ := by
  simp [study, SkillModel.measure, machine, outline, lookup, SkillModel.momentWork, SkillModel.momentLive,
    cold, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- A carrier program must bear the peak of each inference it contains. -/
theorem carrierPeak (prices : Weights) (mastered : MasteryState (Code limits))
    (program : Code limits) (table : Table limits) (moment : Event limits) (mem : moment ∈ outline program)
    (direct : moment.direct = some (.inferAt table .stop)) :
    prices.slot * (table.inputs.length + 1) +
      prices.focus * demand (easy (machine limits) mastered) (.inferAt table .stop) ≤
      (study (machine limits) prices mastered program).live := by
  have localBound : momentLive (machine limits) prices mastered (lookup table) ≤
      momentLive (machine limits) prices mastered moment := by
    induction program generalizing moment with
    | stop => simp [outline] at mem
    | move _ _ ih =>
      rcases List.mem_cons.mp mem with rfl | remaining
      · cases direct
      · exact ih moment remaining direct
    | inferAt other rest ih =>
      rcases List.mem_cons.mp mem with rfl | remaining
      · cases direct; exact Nat.le_refl _
      · exact ih moment remaining direct
    | require _ _ ih =>
      rcases List.mem_cons.mp mem with rfl | remaining
      · cases direct
      · exact ih moment remaining direct
    | sweep sensor body rest bodyIH restIH =>
      rcases List.mem_cons.mp mem with rfl | remaining
      · cases direct
      rcases List.mem_append.mp remaining with child | tail
      · obtain ⟨childMoment, childMember, rfl⟩ := List.mem_map.mp child
        refine Nat.le_trans (bodyIH childMoment childMember direct) ?_
        simp only [momentLive, List.map_cons, List.sum_cons]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_left _ (by omega))
      rcases List.mem_cons.mp tail with rfl | remaining
      · cases direct
      · exact restIH moment remaining direct
  have le := (SkillModel.live_le_iff (machine limits) prices mastered (outline program) _).mp
    (Nat.le_refl _) moment mem
  simpa [momentLive, lookup, cold, machine, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop, study] using Nat.le_trans localBound le

private theorem attention_direct {program : Code limits} {moment : Event limits}
    {frame : List (Code limits)} {key : Code limits} (member : moment ∈ outline program)
    (active : frame ∈ moment.attention) (held : key ∈ frame) :
    ∃ direct ∈ outline program, direct.direct = some key := by
  induction program generalizing moment with
  | stop => simp [outline] at member
  | move step rest ih =>
    rcases List.mem_cons.mp member with rfl | remaining
    · simp [walk] at active
    obtain ⟨source, occurs, binds⟩ := ih remaining active
    exact ⟨source, List.mem_cons_of_mem _ occurs, binds⟩
  | inferAt table rest ih =>
    rcases List.mem_cons.mp member with rfl | remaining
    · simp [lookup] at active
      simp [active] at held
      exact ⟨_, List.mem_cons_self, by simp [lookup, held]⟩
    obtain ⟨source, occurs, binds⟩ := ih remaining active
    exact ⟨source, List.mem_cons_of_mem _ occurs, binds⟩
  | require sensor rest ih =>
    rcases List.mem_cons.mp member with rfl | remaining
    · simp [probe] at active
      simp [active] at held
      exact ⟨_, List.mem_cons_self, by simp [probe, held]⟩
    obtain ⟨source, occurs, binds⟩ := ih remaining active
    exact ⟨source, List.mem_cons_of_mem _ occurs, binds⟩
  | sweep sensor body rest bodyIH restIH =>
    have guardCase (guardFrame : frame = [Code.sweep sensor body .stop]) :
        ∃ direct ∈ outline (.sweep sensor body rest), direct.direct = some key := by
      simp [guardFrame] at held
      exact ⟨_, List.mem_cons_self, by simp [test, held]⟩
    rcases List.mem_cons.mp member with rfl | remaining
    · exact guardCase (by simpa [test] using active)
    rcases List.mem_append.mp remaining with child | afterBody
    · obtain ⟨childMoment, childMember, rfl⟩ := List.mem_map.mp child
      rcases List.mem_cons.mp active with guardFrame | childFrame
      · exact guardCase guardFrame
      obtain ⟨source, occurs, binds⟩ := bodyIH childMember childFrame
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem occurs)), binds⟩
    rcases List.mem_cons.mp afterBody with rfl | inRest
    · exact guardCase (by simpa [resumeAt] using active)
    obtain ⟨source, occurs, binds⟩ := restIH inRest active
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ occurs)), binds⟩

section Execution

variable {Cue : Type} {curriculum : Curriculum (Code limits) Cue} {cue : Cue}
  {mastered : MasteryState (Code limits)} {method : Method (Code limits)}
  {input output : Board limits} {trace : Trace (Code limits)} {visits : List (Code limits)}

/-- Every held key in a licensed execution has a direct binding in a mastered outline. -/
theorem execution_attention_easy (licensed : Licensed curriculum cue mastered method)
    (played : play (machine limits) method input = some (output, trace, visits)) :
    ∀ moment ∈ trace, ∀ frame ∈ moment.attention, ∀ key ∈ frame, easy (machine limits) mastered key := by
  intro moment member frame active key held
  obtain ⟨program, learned, _, occurs⟩ := play_accounted (lawful limits) licensed played moment member
  exact ⟨program, learned, attention_direct (program := program) occurs active held⟩

/-- If all held keys have zero cold demand, live load charges only shared slots. -/
theorem measure_live_eq_slots_of_cold_zero (weights : Weights)
    (zero : ∀ moment ∈ trace, ∀ frame ∈ moment.attention,
      ∀ key ∈ frame, cold (machine limits) mastered key = 0) :
    (SkillModel.measure (machine limits) weights mastered trace).live =
      trace.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0 := by
  classical
  induction trace with
  | nil => rfl
  | cons moment tail ih =>
    have free : momentLive (machine limits) weights mastered moment = weights.slot * moment.shared := by
      unfold momentLive
      rw [(List.map_eq_replicate_iff (b := (0 : Nat))).mpr, List.sum_replicate_nat]
      · simp
      intro frame active
      rw [(List.map_eq_replicate_iff (b := (0 : Nat))).mpr, List.sum_replicate_nat]
      · simp
      intro key held
      exact zero moment List.mem_cons_self frame active key (List.mem_eraseDups.mp held)
    have later := ih (fun item member => zero item (List.mem_cons_of_mem _ member))
    simp only [SkillModel.measure, List.foldr_cons, free] at later ⊢
    rw [later]

private theorem slots_only (weights : Weights)
    (automatic : ∀ moment ∈ trace, ∀ frame ∈ moment.attention,
      ∀ key ∈ frame, easy (machine limits) mastered key) :
    (SkillModel.measure (machine limits) weights mastered trace).live =
      trace.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0 :=
  measure_live_eq_slots_of_cold_zero weights fun moment member frame active key held =>
    cold_eq_zero_of_easy _ (automatic moment member frame active key held)

/-- Only the peak shared-slot charge remains live during a licensed ink execution. -/
theorem execution_live_eq_slots (weights : Weights)
    (licensed : Licensed curriculum cue mastered method)
    (played : play (machine limits) method input = some (output, trace, visits)) :
    (assessCost (machine limits) weights curriculum cue mastered trace visits).live =
      trace.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0 :=
  slots_only weights (execution_attention_easy licensed played)

/-- Unindexed helpers preserve the entire assessment charge of a licensed ink execution. -/
theorem execution_helpers_neutral (weights : Weights) {expanded : MasteryState (Code limits)}
    (grows : ∀ program, mastered program → expanded program)
    (hidden : ∀ program, expanded program → ¬ mastered program → ¬ curriculum.indexed cue program)
    (licensed : Licensed curriculum cue mastered method)
    (played : play (machine limits) method input = some (output, trace, visits)) :
    assessCost (machine limits) weights curriculum cue mastered trace visits =
      assessCost (machine limits) weights curriculum cue expanded trace visits := by
  apply (SkillModel.helpers_neutral (computation := machine limits) weights grows hidden trace visits).2.2.mpr
  have automatic := execution_attention_easy licensed played
  rw [slots_only weights automatic, slots_only weights]
  exact fun moment member frame active key held =>
    easy_mono _ grows (automatic moment member frame active key held)

end Execution

end Ink
