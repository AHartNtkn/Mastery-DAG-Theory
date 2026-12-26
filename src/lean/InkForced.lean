import InkTableReuse
import InkReuse

/-! Forced bindings and the physical work floor of actual ink executions. -/

set_option autoImplicit false

namespace Ink

open SkillModel

variable {limits : Limits}

private def AttentionWitnessed (trace : Trace (Code limits)) : Prop :=
  ∀ moment ∈ trace, ∀ frame ∈ moment.attention, ∀ key ∈ frame,
    ∃ source ∈ trace, source.direct = some key

private theorem witnessed_cons {head : Event limits} {tail : Trace (Code limits)}
    (localBinding : ∀ frame ∈ head.attention, ∀ key ∈ frame, head.direct = some key)
    (rest : AttentionWitnessed tail) : AttentionWitnessed (head :: tail) := by
  intro moment member frame active key held
  rcases List.mem_cons.mp member with rfl | remaining
  · exact ⟨_, List.mem_cons_self, localBinding frame active key held⟩
  · obtain ⟨source, occurs, binds⟩ := rest moment remaining frame active key held
    exact ⟨source, List.mem_cons_of_mem _ occurs, binds⟩

private theorem witnessed_append {head tail : Trace (Code limits)}
    (first : AttentionWitnessed head) (rest : AttentionWitnessed tail) :
    AttentionWitnessed (head ++ tail) := by
  intro moment member frame active key held
  rcases List.mem_append.mp member with earlier | later
  · obtain ⟨source, occurs, binds⟩ := first moment earlier frame active key held
    exact ⟨source, List.mem_append_left _ occurs, binds⟩
  · obtain ⟨source, occurs, binds⟩ := rest moment later frame active key held
    exact ⟨source, List.mem_append_right _ occurs, binds⟩

private theorem witnessed_sweep (sensor : Sensor limits) (body : Code limits)
    {bodyTrace tail : Trace (Code limits)} (inner : AttentionWitnessed bodyTrace)
    (rest : AttentionWitnessed tail) :
    AttentionWitnessed (test sensor body :: (inside sensor body bodyTrace ++ resumeAt sensor body :: tail)) := by
  have iteration : AttentionWitnessed
      (test sensor body :: (inside sensor body bodyTrace ++ [resumeAt sensor body])) := by
    intro moment member frame active key held
    have guardSource (same : frame = [Code.sweep sensor body .stop]) :
        ∃ source ∈ test sensor body :: (inside sensor body bodyTrace ++ [resumeAt sensor body]),
          source.direct = some key := by
      simp [same] at held
      exact ⟨_, List.mem_cons_self, by simp [test, held]⟩
    rcases List.mem_cons.mp member with rfl | remaining
    · exact guardSource (by simpa [test, eq_comm] using active)
    rcases List.mem_append.mp remaining with inBody | returned
    · obtain ⟨child, occurs, rfl⟩ := List.mem_map.mp inBody
      rcases List.mem_cons.mp active with callerFrame | childFrame
      · exact guardSource callerFrame
      obtain ⟨source, present, binds⟩ := inner child occurs frame childFrame key held
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem present)), binds⟩
    · have same : moment = resumeAt sensor body := List.mem_singleton.mp returned
      subst moment
      exact guardSource (by simpa [resumeAt, eq_comm] using active)
  simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
    witnessed_append iteration rest

private theorem eval_witnessed {fuel : Nat} {code : Code limits} {input output : Board limits}
    {commit : Bool} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some ((output, commit), trace)) : AttentionWitnessed trace := by
  induction fuel generalizing code input output commit trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases code <;> rw [eval] at ran
    all_goals try split at ran
    all_goals simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
    · obtain ⟨_, rfl⟩ := ran
      simp [AttentionWitnessed]
    · obtain ⟨⟨⟨_, _⟩, _⟩, child, _, rfl⟩ := ran
      exact witnessed_cons (by simp [walk]) (ih child)
    · obtain ⟨_, _, ⟨⟨_, _⟩, _⟩, child, _, rfl⟩ := ran
      apply witnessed_cons _ (ih child)
      intro frame active key held
      simp [lookup] at active
      simp [lookup, active] at held ⊢
      exact held.symm
    · obtain ⟨⟨⟨_, _⟩, _⟩, child, _, rfl⟩ := ran
      apply witnessed_cons _ (ih child)
      intro frame active key held
      simp [probe] at active
      simp [probe, active] at held ⊢
      exact held.symm
    · obtain ⟨_, rfl⟩ := ran
      simp [AttentionWitnessed, probe]
    · obtain ⟨⟨⟨returned, accepted⟩, bodyTrace⟩, child, continued⟩ := ran
      cases accepted <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at continued
      · obtain ⟨⟨⟨_, _⟩, _⟩, ⟨_, rfl⟩, _, rfl⟩ := continued
        exact witnessed_sweep _ _ (ih child) (by simp [AttentionWitnessed])
      · obtain ⟨⟨⟨_, _⟩, _⟩, later, _, rfl⟩ := continued
        exact witnessed_sweep _ _ (ih child) (ih later)
    · obtain ⟨⟨⟨_, _⟩, _⟩, child, _, rfl⟩ := ran
      apply witnessed_cons _ (ih child)
      intro frame active key held
      simp [test] at active
      simp [test, active] at held ⊢
      exact held.symm

/-- Every held binding has a direct occurrence in the same completed evaluation, including on a decline. -/
theorem eval_attention_direct {fuel : Nat} {code : Code limits} {input output : Board limits}
    {commit : Bool} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some ((output, commit), trace))
    {moment : Event limits} (member : moment ∈ trace)
    {frame : List (Code limits)} (active : frame ∈ moment.attention)
    {key : Code limits} (held : key ∈ frame) :
    ∃ source ∈ trace, source.direct = some key :=
  eval_witnessed ran moment member frame active key held

private theorem attempt_trace_property
    {property : Trace (Code limits) → Prop}
    (append : ∀ {head tail}, property head → property tail → property (head ++ tail))
    (evaluated : ∀ {fuel program input output trace},
      eval fuel program input = some (output, trace) → property trace) {queue : List (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (ran : attempt (machine limits) queue input = some (output, trace, visits)) :
    property trace := by
  induction queue generalizing input trace visits with
  | nil => cases ran
  | cons program rest ih =>
    rw [attempt] at ran
    obtain ⟨⟨⟨display, commit⟩, head⟩, fired, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨fuel, execution⟩ := (fire_iff (machine limits) (lawful limits) _ _ _ _).mp fired
    have first := evaluated (fuel := fuel) execution
    cases commit
    · obtain ⟨⟨_, _, _⟩, remaining, same⟩ := Option.bind_eq_some_iff.mp next
      cases same
      exact append first (ih remaining)
    · cases next
      exact first

private theorem play_trace_property
    {property : Trace (Code limits) → Prop}
    (append : ∀ {head tail}, property head → property tail → property (head ++ tail))
    (evaluated : ∀ {fuel program input output trace},
      eval fuel program input = some (output, trace) → property trace)
    (empty : property []) {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits)) :
    property trace := by
  induction method generalizing input trace visits with
  | nil => cases played; exact empty
  | cons queue rest ih =>
    rw [play] at played
    obtain ⟨⟨_, _, _⟩, ran, next⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨_, _, _⟩, remaining, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    exact append (attempt_trace_property append evaluated ran) (ih remaining)

private theorem play_witnessed {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits)) :
    AttentionWitnessed trace :=
  play_trace_property witnessed_append eval_witnessed (by simp [AttentionWitnessed]) played

/-- Each moment in a completed play occurs in an Ink outline, regardless of licensing. -/
theorem play_moment_in_outline {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits))
    (moment : Event limits) (member : moment ∈ trace) :
    ∃ program, moment ∈ outline program := by
  apply play_trace_property
    (property := fun trace => ∀ event ∈ trace, ∃ program, event ∈ outline program)
    _ _ (by simp) played moment member
  · intro _ _ first rest event occurs
    exact (List.mem_append.mp occurs).elim (first event) (rest event)
  · intro _ program _ _ _ ran event occurs
    exact ⟨program, eval_included ran event occurs⟩

/-- Every held binding during play occurs directly in that play's trace. -/
theorem play_attention_direct {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits))
    {moment : Event limits} (member : moment ∈ trace)
    {frame : List (Code limits)} (active : frame ∈ moment.attention)
    {key : Code limits} (held : key ∈ frame) :
    ∃ source ∈ trace, source.direct = some key :=
  play_witnessed played moment member frame active key held

/-- Work on a trace reaches its tick floor exactly when direct bindings have zero demand. -/
theorem measure_work_eq_ticks_iff_direct_cold_zero (weights : Weights)
    (mastered : MasteryState (Code limits))
    (trace : Trace (Code limits)) :
    (SkillModel.measure (machine limits) weights mastered trace).work =
        weights.tick * (trace.map Moment.ticks).sum ↔
      ∀ moment ∈ trace, ∀ key, moment.direct = some key →
        cold (machine limits) mastered key = 0 := by
  rw [work_eq_tick_add_binding, Nat.add_eq_left, Nat.mul_eq_zero]
  simp only [Nat.ne_of_gt weights.positive.2.1, false_or, List.sum_eq_zero_iff_forall_eq_nat, List.mem_map]
  constructor
  · intro zero moment member key direct
    simpa [directDemand, direct] using zero _ ⟨moment, member, rfl⟩
  · rintro zero _ ⟨moment, member, rfl⟩
    cases direct : moment.direct with
    | none => simp [directDemand, direct]
    | some key => simpa [directDemand, direct] using zero moment member key direct

private theorem witnessed_work_eq_ticks_iff (weights : Weights)
    (mastered : MasteryState (Code limits))
    {trace : Trace (Code limits)} (witnessed : AttentionWitnessed trace) :
    (SkillModel.measure (machine limits) weights mastered trace).work =
        weights.tick * (trace.map Moment.ticks).sum ↔
      (∀ moment ∈ trace, ∀ key, moment.direct = some key →
        cold (machine limits) mastered key = 0) ∧
      (∀ moment ∈ trace, ∀ frame ∈ moment.attention, ∀ key ∈ frame,
        cold (machine limits) mastered key = 0) := by
  rw [measure_work_eq_ticks_iff_direct_cold_zero weights mastered]
  refine ⟨fun zero => ⟨zero, ?_⟩, And.left⟩
  intro moment member frame active key held
  obtain ⟨source, occurs, direct⟩ := witnessed moment member frame active key held
  exact zero source occurs key direct

/-- At any proposed mastery state, a completed evaluation charges only ticks in work exactly
when every binding it uses or holds has zero cold demand. -/
theorem eval_work_eq_ticks_iff (weights : Weights)
    (mastered : MasteryState (Code limits))
    {fuel : Nat} {code : Code limits} {input output : Board limits}
    {commit : Bool} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some ((output, commit), trace)) :
    (SkillModel.measure (machine limits) weights mastered trace).work =
        weights.tick * (trace.map Moment.ticks).sum ↔
      (∀ moment ∈ trace, ∀ key, moment.direct = some key →
        cold (machine limits) mastered key = 0) ∧
      (∀ moment ∈ trace, ∀ frame ∈ moment.attention, ∀ key ∈ frame,
        cold (machine limits) mastered key = 0) :=
  witnessed_work_eq_ticks_iff weights mastered (eval_witnessed ran)

/-- The physical work characterization also covers every visit retained by a completed play. -/
theorem play_work_eq_ticks_iff (weights : Weights)
    (mastered : MasteryState (Code limits))
    {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits)) :
    (SkillModel.measure (machine limits) weights mastered trace).work =
        weights.tick * (trace.map Moment.ticks).sum ↔
      (∀ moment ∈ trace, ∀ key, moment.direct = some key →
        cold (machine limits) mastered key = 0) ∧
      (∀ moment ∈ trace, ∀ frame ∈ moment.attention, ∀ key ∈ frame,
        cold (machine limits) mastered key = 0) :=
  witnessed_work_eq_ticks_iff weights mastered (play_witnessed played)

/-- When measured work charges only ticks on a completed play, its live charge is the
peak shared-slot charge at that same mastery state. -/
theorem play_live_eq_slots_of_work_eq_ticks (weights : Weights)
    (mastered : MasteryState (Code limits))
    {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits))
    (workEq : (SkillModel.measure (machine limits) weights mastered trace).work =
      weights.tick * (trace.map Moment.ticks).sum) :
    (SkillModel.measure (machine limits) weights mastered trace).live =
      trace.foldr (fun moment peak => max (weights.slot * moment.shared) peak) 0 :=
  measure_live_eq_slots_of_cold_zero weights
    ((play_work_eq_ticks_iff weights mastered played).mp workEq).2

/-- A lookup in a play charging only ticks in work needs one automatic table matching its
whole row relation by uniform input-column swaps and row reordering. -/
theorem play_lookup_source_of_work_eq_ticks (weights : Weights)
    (mastered : MasteryState (Code limits))
    {method : Method (Code limits)} {input output : Board limits}
    {trace : Trace (Code limits)} {visits : List (Code limits)}
    (played : play (machine limits) method input = some (output, trace, visits))
    (workEq : (SkillModel.measure (machine limits) weights mastered trace).work =
      weights.tick * (trace.map Moment.ticks).sum)
    {moment : Event limits} (member : moment ∈ trace)
    {table : Table limits} (direct : moment.direct = some (.inferAt table .stop)) :
    ∃ source : Table limits, source.inputs.length = table.inputs.length ∧
      easy (machine limits) mastered (.inferAt source .stop) ∧ ∃ moves : List Nat,
        (moves.foldl (fun items index => items.map (turn index)) source.rows).Perm table.rows :=
  (table_demand_zero_iff _ table).mp
    (((play_work_eq_ticks_iff weights mastered played).mp workEq).1 moment member _ direct)

end Ink
