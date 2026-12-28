import InkControlStudy
import InkPreparation

/-! The study floor for an ordered sequence of already acquired straight-line
blocks. The result concerns the specified instructions on successfully
traversed boards. An alternative implementation of the same task can have
a different outline. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel

variable {limits : Limits}

/-- A straight-line block has moves, successful lookup instructions, and a
sequential return. Whether each lookup succeeds depends on the entry board. -/
inductive Straight : Code limits → Prop where
  | stop : Straight .stop
  | move {step rest} : Straight rest → Straight (.move step rest)
  | lookup {table rest} : Straight rest → Straight (.inferAt table rest)

/-- Physical work in the initial sequence of moves and lookups of a term. -/
def prefixWork (prices : Weights) : Term limits → Nat
  | .move _ rest => prices.tick * (Ink.walk (limits := limits)).ticks + prefixWork prices rest
  | .inferAt table rest => prices.tick * (Ink.lookup table).ticks + prefixWork prices rest
  | _ => 0

/-- Physical peak in the same initial sequence. Moves take no extra slots. -/
def prefixPeak (prices : Weights) : Term limits → Nat
  | .move _ rest => prefixPeak prices rest
  | .inferAt table rest => max (prices.slot * (Ink.lookup table).shared) (prefixPeak prices rest)
  | _ => 0

private theorem splice_bounds (prices : Weights) (source : Code limits) (rest : Term limits) :
    prefixWork prices (Term.splice source rest) ≤
        prefixWork prices (Term.ofCode source) + prefixWork prices rest ∧
    prefixPeak prices (Term.splice source rest) ≤
        max (prefixPeak prices (Term.ofCode source)) (prefixPeak prices rest) := by
  induction source with
  | stop => simp [Term.ofCode, Term.splice, prefixWork, prefixPeak]
  | move step tail ih =>
    simp only [Term.ofCode, Term.splice, prefixWork, prefixPeak] at ih ⊢
    obtain ⟨workBound, peakBound⟩ := ih
    exact ⟨by omega, peakBound⟩
  | inferAt table tail ih =>
    simp only [Term.ofCode, Term.splice, prefixWork, prefixPeak] at ih ⊢
    obtain ⟨firstWork, firstPeak⟩ := ih
    exact ⟨by omega, by omega⟩
  | require sensor tail ih => cases sensor <;> simp [Term.splice, Term.require, prefixWork, prefixPeak]
  | sweep => simp [Term.splice, prefixWork, prefixPeak]

/-- A derivation pays at least the physical work and peak of the written
straight-line prefix, regardless of what procedures have been learned. -/
theorem Derives.prefix_floor {prices : Weights} {earlier resulting : Memory limits}
    {mode scope term learned work peak}
    (derived : Derives prices earlier resulting mode scope term learned work peak) :
    prefixWork prices term ≤ work ∧ prefixPeak prices term ≤ peak := by
  induction derived with
  | move _ ih =>
    simp only [prefixWork, prefixPeak]
    obtain ⟨workBound, peakBound⟩ := ih
    exact ⟨by omega, peakBound⟩
  | lookup _ ih =>
    simp only [prefixWork, prefixPeak]
    obtain ⟨firstWork, firstPeak⟩ := ih
    exact ⟨by omega, by omega⟩
  | @reuse scope source rest sourceWork sourcePeak learned work peak invoked known outline tail sourceFloor tailFloor =>
    obtain ⟨workBound, peakBound⟩ := splice_bounds prices source rest
    obtain ⟨sourceWork, sourcePeak⟩ := sourceFloor
    obtain ⟨tailWork, tailPeak⟩ := tailFloor
    exact ⟨by omega, by omega⟩
  | _ => simp [prefixWork, prefixPeak]

/-- Straight-line physical preparation charges the original outline at any scope. -/
theorem Straight.physical {source : Code limits} (straight : Straight source)
    (prices : Weights) (earlier resulting : Memory limits) (scope : Scope limits) :
    Derives prices earlier resulting .physical scope (Term.ofCode source) []
      (Preparation.physicalWork prices source) (Preparation.physicalPeak prices source) := by
  induction straight generalizing scope with
  | stop => exact .stop
  | @move step rest tail ih =>
    simpa [Term.ofCode, Term.splice, Preparation.physicalWork, Preparation.physicalPeak,
      Ink.outline, Ink.walk] using (Derives.move (step := step) (scope := scope) (ih _))
  | lookup tail ih =>
    exact .lookup (ih _)

private theorem Straight.splice_cost {source : Code limits} (straight : Straight source)
    (prices : Weights) (rest : Term limits) :
    prefixWork prices (Term.splice source rest) =
        Preparation.physicalWork prices source + prefixWork prices rest ∧
    prefixPeak prices (Term.splice source rest) =
        max (Preparation.physicalPeak prices source) (prefixPeak prices rest) := by
  induction straight with
  | stop =>
    simp [Term.splice, Preparation.physicalWork, Preparation.physicalPeak, Ink.outline]
  | move tail ih =>
    simp [Term.splice, prefixWork, prefixPeak, Preparation.physicalWork,
      Preparation.physicalPeak, Ink.outline, Ink.walk, ih.1, ih.2, Nat.add_assoc]
  | lookup tail ih =>
    simp [Term.splice, prefixWork, prefixPeak, Preparation.physicalWork,
      Preparation.physicalPeak, Ink.outline, ih.1, ih.2, Nat.add_assoc, Nat.max_assoc]

/-- Inline the blocks, preserving their order and sharing the final return. -/
def sequence (blocks : List (Code limits)) : Term limits :=
  blocks.foldr Term.splice .stop

/-- There is a board path through the blocks in order, on successful replies. -/
inductive Traverses (resulting : Memory limits) :
    List (Code limits) → Board limits → Board limits → Prop where
  | done (board) : Traverses resulting [] board board
  | next {source remaining input middle output}
      (straight : Straight source)
      (ran : Runs resulting (Term.ofCode source) input middle true)
      (rest : Traverses resulting remaining middle output) :
      Traverses resulting (source :: remaining) input output

/-- Reusing the known blocks leaves no decision to learn and attains both coordinates of the physical floor.
The path witnesses every invocation required by the study rule. -/
theorem Traverses.study_at_floor {prices : Weights} {earlier resulting : Memory limits}
    {blocks : List (Code limits)} {input output : Board limits}
    (path : Traverses resulting blocks input output) :
    ∀ {scope : Scope limits}, scope input →
      (∀ source ∈ blocks, Term.ofCode source ∈ earlier.procedures) →
      Derives prices earlier resulting .study scope (sequence blocks) []
        (prefixWork prices (sequence blocks)) (prefixPeak prices (sequence blocks)) := by
  induction path with
  | done =>
    intro scope entered known
    exact .stop
  | @next source remaining input middle output straight ran rest ih =>
    intro scope entered known
    have suffix := ih (scope := After resulting scope (Term.ofCode source) true)
      ⟨input, entered, ran⟩ (fun block present => known block (List.mem_cons_of_mem _ present))
    change Derives prices earlier resulting .study scope (Term.splice source (sequence remaining)) []
      (prefixWork prices (Term.splice source (sequence remaining)))
      (prefixPeak prices (Term.splice source (sequence remaining)))
    rw [(straight.splice_cost prices (sequence remaining)).1,
      (straight.splice_cost prices (sequence remaining)).2]
    exact .reuse ⟨input, entered⟩ (known source (by simp))
      (straight.physical prices earlier resulting scope) suffix

/-- A stack of calls runs each next block on the previous successful reply.
The other reply declines the enclosing procedure. -/
def calls (blocks : List (Code limits)) : Term limits :=
  blocks.foldr (fun source rest => .call (Term.ofCode source) rest .decline) .stop

/-- Physical study work for the written calls includes a call, return, and decline arm at each block. -/
def callWork (prices : Weights) (blocks : List (Code limits)) : Nat :=
  blocks.foldr (fun source rest =>
    prices.tick * 2 + Preparation.physicalWork prices source + rest + prices.tick) 0

/-- The fresh call decision and suspended return destination are held over the
physical callee outline. -/
def callPeak (prices : Weights) (blocks : List (Code limits)) : Nat :=
  blocks.foldr (fun source rest =>
    max (prices.slot + decisionFocus prices .study + Preparation.physicalPeak prices source) (max rest 0)) 0

/-- The decisions of the written calls. Each call is new even when its target is mastered. -/
def callDecisions (blocks : List (Code limits)) : List (Installation.Key limits) :=
  match blocks with
  | [] => []
  | source :: rest => .call (Term.ofCode source) (calls rest) .decline :: callDecisions rest

/-- The ordinary call rule charges the displayed fees and held slots. -/
theorem Traverses.study_calls {prices : Weights} {earlier resulting : Memory limits}
    {blocks : List (Code limits)} {input output : Board limits}
    (path : Traverses resulting blocks input output) :
    ∀ {scope : Scope limits}, (∀ source ∈ blocks, Term.ofCode source ∈ earlier.procedures) →
      Derives prices earlier resulting .study scope (calls blocks)
        (callDecisions blocks) (callWork prices blocks) (callPeak prices blocks) := by
  induction path with
  | done =>
    intro scope known
    exact .stop
  | @next source remaining input middle output straight ran rest ih =>
    intro scope known
    have outline := Derives.call (known source (by simp))
      (straight.physical prices earlier resulting scope)
      (ih (scope := After resulting scope (Term.ofCode source) true)
        (fun block present => known block (List.mem_cons_of_mem _ present)))
      (.decline (prices := prices) (earlier := earlier) (resulting := resulting) (mode := .study))
    rw [List.append_nil] at outline
    exact outline

/-- At any common prices, the study work of the written calls exceeds the
attained floor by the per-block call and decline charges. -/
theorem Traverses.callWork_eq {resulting : Memory limits} {blocks : List (Code limits)}
    {input output : Board limits} (path : Traverses resulting blocks input output) (prices : Weights) :
    callWork prices blocks = prefixWork prices (sequence blocks) +
      blocks.length * (prices.tick * 2 + prices.tick) := by
  induction path with
  | done => simp [callWork, sequence, prefixWork]
  | @next source remaining input middle output straight ran rest ih =>
    change prices.tick * 2 + Preparation.physicalWork prices source +
      callWork prices remaining + prices.tick =
      prefixWork prices (Term.splice source (sequence remaining)) +
        (remaining.length + 1) * (prices.tick * 2 + prices.tick)
    rw [(straight.splice_cost prices (sequence remaining)).1, ih, Nat.add_mul]
    omega

/-- The study peak of inlining the same blocks cannot exceed that of the
written calls. -/
theorem Traverses.peak_le_callPeak {resulting : Memory limits} {blocks : List (Code limits)}
    {input output : Board limits} (path : Traverses resulting blocks input output) (prices : Weights) :
    prefixPeak prices (sequence blocks) ≤ callPeak prices blocks := by
  induction path with
  | done => exact Nat.le_refl _
  | @next source remaining input middle output straight ran rest ih =>
    change prefixPeak prices (Term.splice source (sequence remaining)) ≤
      max (prices.slot + decisionFocus prices .study + Preparation.physicalPeak prices source)
        (max (callPeak prices remaining) 0)
    rw [(straight.splice_cost prices (sequence remaining)).2]
    omega

end Ink.Control.Study

namespace Ink.Control

open SkillModel

variable {limits : Limits}

private theorem append_run {memory : Memory limits} {start middle finish : State limits}
    {first rest : Trace} (before : Run memory start first middle)
    (after : Run memory middle rest finish) :
    Run memory start (first ++ rest) finish := by
  revert after
  induction before with
  | refl =>
    intro after
    exact after
  | step head remaining ih =>
    intro after
    exact .step head (ih after)

/-- An actual successful call wraps the callee's run with paid dispatch and
return intervals. The callee runs while the return frame is live. -/
theorem Run.successful_call {memory : Memory limits} {target success onDecline : Term limits}
    {input output : Board limits} {stack : List (Frame limits)} {trace : Trace}
    (known : target ∈ memory.procedures)
    (body : Run memory ⟨input, enter target, .call success onDecline :: stack⟩ trace
      ⟨output, .reply true, .call success onDecline :: stack⟩) :
    Run memory ⟨input, enter (.call target success onDecline), stack⟩
      (physical stack 1 1 0 :: (trace ++ [physical (.call success onDecline :: stack) 1 0 0]))
      ⟨output, enter success, stack⟩ :=
  .step (.call input stack target success onDecline known)
    (append_run body (.step (.resumeCall output stack success onDecline true) (.refl _)))

/-- Call dispatch and return add two ticks, create no marks, and make the
return destination live even if the callee has no paid interval. -/
theorem call_boundary_charge (prices : Weights) (law : Overlap.Law)
    (stack : List (Frame limits)) (success onDecline : Term limits) (trace : Trace) :
    let wrapped := charge prices law
      (physical stack 1 1 0 :: (trace ++ [physical (.call success onDecline :: stack) 1 0 0]))
    wrapped.work = (charge prices law trace).work + prices.tick * 2 ∧
      wrapped.marks = (charge prices law trace).marks ∧
      prices.slot * (stack.length + 1) ≤ wrapped.live := by
  simp only [charge, physical, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
    List.sum_append, List.sum_nil, List.foldr_cons, Option.map_none, Option.getD,
    Nat.mul_one, Nat.add_zero, Nat.zero_add]
  exact ⟨by omega, True.intro, Nat.le_max_left _ _⟩

/-- A suspended caller raises physical load at every paid interval by one
slot before applying the slot price. -/
theorem physical_frame_slots (stack : List (Frame limits)) (frame : Frame limits)
    (ticks slots marks : Nat) :
    (physical (frame :: stack) ticks slots marks).slots =
      (physical stack ticks slots marks).slots + 1 := by
  simp only [physical, List.length_cons]
  omega

open Classical in
/-- Adding procedures cannot lower read interference for fixed evidence and
a fixed selected consequence. Splicing can change that consequence, so this
comparison does not order interference for arbitrary spliced and called runs. -/
theorem interference_le_of_procedures_included (law : Overlap.Law)
    {before after : Memory limits} (included : before.procedures ⊆ after.procedures)
    (facts : Observation limits) (selected : Consequence limits) :
    law.price (responseProfile before facts selected) ≤
      law.price (responseProfile after facts selected) := by
  classical
  have associationsIncluded : before.associations ⊆ after.associations := by
    intro entry present
    obtain ⟨term, mastered, generated⟩ := List.mem_flatMap.mp present
    exact List.mem_flatMap.mpr ⟨term, included mastered, generated⟩
  unfold responseProfile
  apply Overlap.price_monotone law
  intro entry present
  obtain ⟨raw, learned, same⟩ := List.mem_map.mp present
  exact List.mem_map.mpr ⟨raw, associationsIncluded learned, same⟩

end Ink.Control
