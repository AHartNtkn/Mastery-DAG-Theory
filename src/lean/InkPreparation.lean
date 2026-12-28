import InkProcedure

/-! Study of an intact Ink procedure using whole procedures and deliberate bindings. -/

set_option autoImplicit false

namespace Ink.Preparation

open SkillModel

variable {limits : Limits}

/-- A whole procedure is available if a mastered program has the same labeled runs. -/
def Available (mastered : Code limits → Prop) (segment : Code limits) : Prop :=
  ∃ source, mastered source ∧ Procedure.Equivalent source segment

/-- Continue at a sequential return. Sweep bodies keep their own returns. -/
def append : Code limits → Code limits → Code limits
  | .stop, suffix => suffix
  | .move step rest, suffix => .move step (append rest suffix)
  | .inferAt recollection rest, suffix => .inferAt recollection (append rest suffix)
  | .require sensor rest, suffix => .require sensor (append rest suffix)
  | .sweep sensor body rest, suffix => .sweep sensor body (append rest suffix)

/-- Physical work of a written outline. -/
def physicalWork (prices : Weights) (program : Code limits) : Nat :=
  ((outline program).map fun moment => prices.tick * moment.ticks).sum

/-- Physical holding load of a written outline. -/
def physicalPeak (prices : Weights) (program : Code limits) : Nat :=
  (outline program).foldr (fun moment peak => max (prices.slot * moment.shared) peak) 0

/-- A cold sweep holds one return slot and its guard binding through its body.
An empty body has no interval. -/
def heldBodyPeak (prices : Weights) (body : Code limits) (peak : Nat) : Nat :=
  match body with
  | .stop => 0
  | _ => prices.slot + prices.focus + peak

/-- Entry boards of completed executions, including declines. -/
def Completed (code : Code limits) (board : Board limits) : Prop :=
  ∃ output actions, Procedure.Runs code board output actions

/-- Scope reached by a successful segment before its suffix starts. -/
def After (scope : Board limits → Prop) (segment : Code limits) (board : Board limits) : Prop :=
  ∃ input actions, scope input ∧ Procedure.Runs segment input (board, true) actions

/-- Boards at the head of a sweep after zero or more committed iterations. -/
inductive SweepHead (scope : Board limits → Prop) (sensor : Sensor limits) (body : Code limits) :
    Board limits → Prop where
  | entry {board} (entered : scope board) : SweepHead scope sensor body board
  | advance {board next actions} (head : SweepHead scope sensor body board)
      (passed : sees board sensor = true) (ran : Procedure.Runs body board (next, true) actions) :
      SweepHead scope sensor body next

/-- Price a realization at its entry scope. Reuse needs an invocation and covers a
whole sequential prefix. -/
inductive Derives (prices : Weights) (mastered : Code limits → Prop) :
    (Board limits → Prop) → Code limits → Nat → Nat → Prop where
  | stop {scope} : Derives prices mastered scope .stop 0 0
  | move {scope} {step : UnitStep} {rest : Code limits} {work peak : Nat}
      (tail : Derives prices mastered
        (fun board => ∃ input, scope input ∧ board = { input with pos := shift input.pos step.val })
        rest work peak) :
      Derives prices mastered scope (.move step rest) (prices.tick * (walk (limits := limits)).ticks + work) peak
  | probe {scope} {sensor : Sensor limits} {rest : Code limits} {work peak : Nat}
      (tail : Derives prices mastered (fun board => scope board ∧ sees board sensor = true) rest work peak) :
      Derives prices mastered scope (.require sensor rest)
        (prices.tick * (Ink.probe sensor).ticks + prices.bind + work)
        (max (prices.slot * (Ink.probe sensor).shared + prices.focus) peak)
  | lookup {scope} {recollection : Recollection limits} {rest : Code limits} {work peak : Nat}
      (tail : Derives prices mastered
        (fun board => ∃ input, scope input ∧ fill recollection input = some board) rest work peak) :
      Derives prices mastered scope (.inferAt recollection rest)
        (prices.tick * (Ink.lookup recollection).ticks + prices.bind * descriptionSize (.inferAt recollection .stop) + work)
        (max (prices.slot * (Ink.lookup recollection).shared + prices.focus * descriptionSize (.inferAt recollection .stop)) peak)
  | sweep {scope} {sensor : Sensor limits} {body rest : Code limits}
      {bodyWork bodyPeak restWork restPeak : Nat}
      (child : Derives prices mastered
        (fun board => SweepHead scope sensor body board ∧ sees board sensor = true) body bodyWork bodyPeak)
      (tail : Derives prices mastered
        (fun board => SweepHead scope sensor body board ∧ sees board sensor = false) rest restWork restPeak) :
      Derives prices mastered scope (.sweep sensor body rest)
        (prices.tick * (test sensor body).ticks + prices.bind + bodyWork +
          prices.tick * (resumeAt sensor body).ticks + restWork)
        (max (prices.slot + prices.focus) (max (heldBodyPeak prices body bodyPeak) restPeak))
  | reuse {scope} {segment rest : Code limits} {work peak : Nat}
      (invoked : ∃ board, scope board)
      (known : Available mastered segment)
      (tail : Derives prices mastered (After scope segment) rest work peak) :
      Derives prices mastered scope (append segment rest)
        (physicalWork prices segment + work) (max (physicalPeak prices segment) peak)

/-- A single equivalent realization witnesses both charges for a target. -/
def Achievable (prices : Weights) (mastered : Code limits → Prop)
    (target : Code limits) (work peak : Nat) : Prop :=
  ∃ realization, Procedure.Equivalent realization target ∧
    Derives prices mastered (Completed realization) realization work peak

variable {prices : Weights} {mastered later : Code limits → Prop}
  {scope : Board limits → Prop} {code other : Code limits} {work peak : Nat}

/-- Inclusion of available equivalence classes preserves every derivation. -/
theorem Derives.transfer (derivation : Derives prices mastered scope code work peak)
    (incl : ∀ segment, Available mastered segment → Available later segment) :
    Derives prices later scope code work peak := by
  induction derivation with
  | stop => exact .stop
  | move _ tail => exact .move tail
  | probe _ tail => exact .probe tail
  | lookup _ tail => exact .lookup tail
  | sweep _ _ child tail => exact .sweep child tail
  | reuse invoked known _ tail => exact .reuse invoked (incl _ known) tail

/-- A witness remains achievable whenever its available procedures remain available. -/
theorem Achievable.transfer (achievable : Achievable prices mastered code work peak)
    (incl : ∀ segment, Available mastered segment → Available later segment) :
    Achievable prices later code work peak := by
  obtain ⟨realization, equivalent, derivation⟩ := achievable
  exact ⟨realization, equivalent, derivation.transfer incl⟩

/-- Additional mastery preserves the achievable charge pairs. -/
theorem Achievable.monotone (achievable : Achievable prices mastered code work peak)
    (incl : ∀ source, mastered source → later source) :
    Achievable prices later code work peak :=
  achievable.transfer fun _ ⟨source, learned, same⟩ => ⟨source, incl _ learned, same⟩

/-- Available equivalence classes and target equivalence determine achievable charges. -/
theorem Achievable.congr (same : Procedure.Equivalent code other)
    (available : ∀ segment, Available mastered segment ↔ Available later segment) :
    Achievable prices mastered code work peak ↔ Achievable prices later other work peak := by
  constructor
  · rintro ⟨realization, equivalent, derivation⟩
    exact ⟨realization, equivalent.trans same, derivation.transfer fun segment => (available segment).mp⟩
  · rintro ⟨realization, equivalent, derivation⟩
    exact ⟨realization, equivalent.trans same.symm, derivation.transfer fun segment => (available segment).mpr⟩

/-- Every written program can be studied with raw items and cold bindings. -/
theorem raw (prices : Weights) (mastered : Code limits → Prop) (program : Code limits) (scope : Board limits → Prop) :
    ∃ work peak, Derives prices mastered scope program work peak := by
  induction program generalizing scope with
  | stop => exact ⟨0, 0, .stop⟩
  | move _ _ ih =>
    obtain ⟨_, _, tail⟩ := ih _
    exact ⟨_, _, .move tail⟩
  | require _ _ ih =>
    obtain ⟨_, _, tail⟩ := ih _
    exact ⟨_, _, .probe tail⟩
  | inferAt _ _ ih =>
    obtain ⟨_, _, tail⟩ := ih _
    exact ⟨_, _, .lookup tail⟩
  | sweep _ _ _ childIH tailIH =>
    obtain ⟨_, _, child⟩ := childIH _
    obtain ⟨_, _, tail⟩ := tailIH _
    exact ⟨_, _, .sweep child tail⟩

private theorem outline_append (segment rest : Code limits) :
    outline (append segment rest) = outline segment ++ outline rest := by
  induction segment with
  | stop => rfl
  | move _ _ ih | inferAt _ _ ih | require _ _ ih => simp [append, outline, ih]
  | sweep _ _ _ _ ih => simp [append, outline, ih, List.append_assoc]

private theorem work_inside (prices : Weights) (sensor : Sensor limits) (body : Code limits)
    (trace : Trace (Code limits)) :
    ((inside sensor body trace).map fun moment => prices.tick * moment.ticks).sum =
      (trace.map fun moment => prices.tick * moment.ticks).sum := by
  simp [inside, suspend, List.map_map, Function.comp_def]

/-- Deliberate charges can only add work beyond the physical outline. -/
theorem Derives.physicalWork_le (derivation : Derives prices mastered scope code work peak) :
    physicalWork prices code ≤ work := by
  induction derivation with
  | stop => simp [physicalWork, outline]
  | move _ ih | probe _ ih | lookup _ ih =>
    simp only [physicalWork, outline, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | sweep _ _ childIH tailIH =>
    simp only [physicalWork, outline, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, work_inside] at childIH tailIH ⊢
    omega
  | reuse _ _ _ ih =>
    simp only [physicalWork, outline_append, List.map_append, List.sum_append] at ih ⊢
    omega

private theorem tracePeak_le_iff (prices : Weights) (trace : Trace (Code limits)) (cap : Nat) :
    trace.foldr (fun moment peak => max (prices.slot * moment.shared) peak) 0 ≤ cap ↔
      ∀ moment ∈ trace, prices.slot * moment.shared ≤ cap := by
  induction trace with
  | nil => simp
  | cons _ _ ih => simp [Nat.max_le, ih]

private theorem physicalPeak_le_iff (prices : Weights) (program : Code limits) (cap : Nat) :
    physicalPeak prices program ≤ cap ↔
      ∀ moment ∈ outline program, prices.slot * moment.shared ≤ cap :=
  tracePeak_le_iff prices (outline program) cap

private theorem bodySlots_le (prices : Weights) {body : Code limits} {peak : Nat}
    (fits : physicalPeak prices body ≤ peak) {moment : Event limits}
    (mem : moment ∈ outline body) :
    prices.slot * (1 + moment.shared) ≤ heldBodyPeak prices body peak := by
  have bound := (physicalPeak_le_iff prices body peak).mp fits moment mem
  cases body <;> simp_all [outline, heldBodyPeak, Nat.mul_add] <;> omega

/-- Every derivation retains the physical holdings in the outline, including suspended callers. -/
theorem Derives.physicalPeak_le (derivation : Derives prices mastered scope code work peak) :
    physicalPeak prices code ≤ peak := by
  induction derivation with
  | stop => simp [physicalPeak, outline]
  | move _ ih => simpa [physicalPeak, outline, walk] using ih
  | probe _ ih =>
    simp only [physicalPeak, outline, List.foldr_cons, Nat.max_le] at ih ⊢
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _),
      Nat.le_trans ih (Nat.le_max_right _ _)⟩
  | lookup _ ih =>
    simp only [physicalPeak, outline, List.foldr_cons, Nat.max_le] at ih ⊢
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _),
      Nat.le_trans ih (Nat.le_max_right _ _)⟩
  | sweep _ _ bodyFits restFits =>
    apply (physicalPeak_le_iff _ _ _).mpr
    intro moment mem
    rcases List.mem_cons.mp mem with rfl | remaining
    · simp only [test, Nat.mul_one]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
    rcases List.mem_append.mp remaining with inBody | afterBody
    · obtain ⟨child, childMem, rfl⟩ := List.mem_map.mp inBody
      exact Nat.le_trans (bodySlots_le _ bodyFits childMem)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    rcases List.mem_cons.mp afterBody with rfl | inRest
    · simp only [resumeAt, Nat.mul_one]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
    exact Nat.le_trans ((physicalPeak_le_iff _ _ _).mp restFits moment inRest)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | reuse _ _ _ ih =>
    apply (physicalPeak_le_iff _ _ _).mpr
    intro moment mem
    rw [outline_append] at mem
    rcases List.mem_append.mp mem with first | after
    · exact Nat.le_trans ((physicalPeak_le_iff _ _ _).mp (Nat.le_refl _) moment first)
        (Nat.le_max_left _ _)
    · exact Nat.le_trans ((physicalPeak_le_iff _ _ _).mp ih moment after)
        (Nat.le_max_right _ _)

/-- A lookup at the start of an unprepared realization bears its full raw peak. -/
private theorem firstLookup_peak_of_eq {recollection : Recollection limits} {rest : Code limits}
    (derivation : Derives prices (fun _ => False) scope code work peak)
    (starts : code = .inferAt recollection rest) :
    prices.slot * (Ink.lookup recollection).shared + prices.focus * max 1 recollection.items.length ≤ peak := by
  cases derivation with
  | stop | move | probe | sweep => cases starts
  | lookup _ =>
    cases starts
    exact Nat.le_max_left _ _
  | reuse _ known _ =>
    obtain ⟨_, impossible, _⟩ := known
    exact impossible.elim

/-- A lookup at the start of an unprepared realization bears its full raw peak. -/
theorem Derives.firstLookup_peak {recollection : Recollection limits} {rest : Code limits}
    (derivation : Derives prices (fun _ => False) scope (.inferAt recollection rest) work peak) :
    prices.slot * (Ink.lookup recollection).shared + prices.focus * max 1 recollection.items.length ≤ peak :=
  firstLookup_peak_of_eq derivation rfl

end Ink.Preparation
