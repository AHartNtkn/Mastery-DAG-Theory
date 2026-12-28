import InkFractionCompare
import InkDividePreparation

/-! Preparation of the paired cross-product procedure and its comparison. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Grade4.InkFractionCompare
open Ink Ink.Procedure Ink.Preparation InkBand
open InkDecimal (limits weights offset)

private theorem sweepExit {scope : Board limits → Prop} {sensor : Sensor limits}
    {body : Code limits} {input out : Board limits} (entered : SweepHead scope sensor body input)
    {labels : List (Action limits)} (ran : Runs (.sweep sensor body .stop) input (out,true) labels) :
    SweepHead scope sensor body out ∧ sees out sensor = false := by
  obtain ⟨fuel, trace, worked⟩ := ran
  have evaluation := eval_iff_exists_actions.mpr ⟨labels,worked⟩
  clear worked labels
  induction fuel generalizing input trace with
  | zero => simp [eval] at evaluation
  | succ fuel ih =>
    by_cases seen : sees input sensor = true
    · rw [eval] at evaluation
      simp only [seen, ite_true, bind, Option.bind_eq_some_iff, pure] at evaluation
      obtain ⟨⟨⟨middle,commit⟩,trace₁⟩, first, next⟩ := evaluation
      cases commit with
      | false => simp [Option.bind] at next
      | true =>
        simp only [ite_true, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at next
        obtain ⟨⟨⟨last,accepted⟩,trace₂⟩, rest, same, _⟩ := next
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        obtain ⟨acts, child⟩ := eval_iff_exists_actions.mp first
        exact ih (.advance entered seen ⟨fuel,trace₁,child⟩) trace₂ rest
    · have absent : sees input sensor = false := by
        cases h : sees input sensor <;> simp_all
      rw [eval] at evaluation
      simp only [absent, Bool.false_eq_true, ite_false, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at evaluation
      obtain ⟨⟨⟨last,accepted⟩,trace₂⟩, rest, same, _⟩ := evaluation
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      cases fuel with
      | zero => simp [eval] at rest
      | succ fuel =>
        simp [eval] at rest
        obtain ⟨rfl,_⟩ := rest
        exact ⟨entered, absent⟩

private abbrev col := InkMultiply.columnFor .interleaved
private abbrev rewindSensor : Sensor limits := .occupied (offset (-4) (-3))
private abbrev rewind : Code limits := .sweep rewindSensor retreat .stop
private abbrev head : Sensor limits := .occupied (offset 0 0)

private def afterLookup (scope : Board limits → Prop) (table : Recollection limits) : Board limits → Prop :=
  fun out => ∃ input, scope input ∧ fill table input = some out

private def afterMove (scope : Board limits → Prop) (step : UnitStep) : Board limits → Prop :=
  fun out => ∃ input, scope input ∧ out = {input with pos := shift input.pos step.val}

private def afterSweep (scope : Board limits → Prop) (sensor : Sensor limits)
    (body : Code limits) : Board limits → Prop :=
  fun out => SweepHead scope sensor body out ∧ sees out sensor = false

private def afterTrack (scope : Board limits → Prop) : Board limits → Prop :=
  afterSweep (afterSweep scope InkMultiply.hasAccumulator col) rewindSensor retreat

private theorem track_completed {scope : Board limits → Prop} {input out : Board limits}
    {actions : List (Action limits)} (entry : scope input)
    (ran : Runs track input (out,true) actions) : afterTrack scope out := by
  have stacked : Runs (append (.sweep InkMultiply.hasAccumulator col .stop) rewind) input (out,true) actions := ran
  rcases runs_append.mp stacked with ⟨declined,_⟩ | ⟨middle,_,_,front,tail,_⟩
  · contradiction
  · exact sweepExit (.entry (sweepExit (.entry entry) front)) tail

private theorem trackStudy {mastered : Code limits → Prop} {scope : Board limits → Prop}
    {suffix : Code limits} {work peak : Nat}
    (columnKnown : Available mastered col)
    (invoked : ∃ board, scope board ∧ sees board InkMultiply.hasAccumulator = true)
    (after : Derives weights mastered (afterTrack scope) suffix work peak) :
    Derives weights mastered scope (append track suffix) (58+work) (max 5 peak) := by
  obtain ⟨input, entry, visible⟩ := invoked
  have cold : Derives weights mastered scope (append track suffix)
      (weights.tick * (test InkMultiply.hasAccumulator col).ticks + weights.bind +
        (physicalWork weights col + 0) + weights.tick * (resumeAt InkMultiply.hasAccumulator col).ticks +
        (weights.tick * (test rewindSensor retreat).ticks + weights.bind +
          4 + weights.tick * (resumeAt rewindSensor retreat).ticks + work))
      (max (weights.slot + weights.focus)
        (max (heldBodyPeak weights col (max (physicalPeak weights col) 0))
          (max (weights.slot + weights.focus) (max (heldBodyPeak weights retreat 0) peak)))) := by
    exact .sweep (.reuse ⟨input,.entry entry,visible⟩ columnKnown .stop)
      (.sweep (.move (.move (.move (.move .stop)))) after)
  have simplifyPeak : max 2 (max 5 (max 2 (max 2 peak))) = max 5 peak := by
    omega
  change Derives weights mastered scope (append track suffix) (50+(8+work))
    (max 2 (max 5 (max 2 (max 2 peak)))) at cold
  simpa only [simplifyPeak, ← Nat.add_assoc] using cold

/-- A real one-band worksheet witnesses use of the practiced column on both tracks. -/
private def trackSpecimen : FractionForm × FractionForm := (⟨1,1,by decide⟩,⟨1,1,by decide⟩)

private theorem invokedTracks (target : Code limits)
    (full : Completed target (display trackSpecimen)) :
    let bandScope := fun b => SweepHead (Completed target) head twoProductsBand b ∧ sees b head = true
    let firstScope := afterLookup (afterLookup bandScope leftHeaderCopy) rightHeaderCopy
    let secondScope := afterMove (afterMove (afterTrack firstScope) east) east
    (∃ b, firstScope b ∧ sees b InkMultiply.hasAccumulator = true) ∧
    (∃ b, secondScope b ∧ sees b InkMultiply.hasAccumulator = true) := by
  let input := display trackSpecimen
  have playing : SweepHead (Completed target) head twoProductsBand input ∧ sees input head = true :=
    ⟨.entry full, by decide +kernel⟩
  let firstBoard := (fill leftHeaderCopy input).getD input
  let secondBoard := (fill rightHeaderCopy firstBoard).getD firstBoard
  have markLeft : fill leftHeaderCopy input = some firstBoard := by
    have valid : (fill leftHeaderCopy input).isSome = true := by decide +kernel
    obtain ⟨result, same⟩ := Option.isSome_iff_exists.mp valid
    simp [firstBoard, same]
  have markRight : fill rightHeaderCopy firstBoard = some secondBoard := by
    have valid : (fill rightHeaderCopy firstBoard).isSome = true := by decide +kernel
    obtain ⟨result, same⟩ := Option.isSome_iff_exists.mp valid
    simp [secondBoard, same]
  have firstScope : afterLookup (afterLookup
      (fun b => SweepHead (Completed target) head twoProductsBand b ∧ sees b head = true)
      leftHeaderCopy) rightHeaderCopy secondBoard :=
    ⟨firstBoard,⟨input,playing,markLeft⟩,markRight⟩
  have leftVisible : sees secondBoard InkMultiply.hasAccumulator = true := by decide +kernel
  let result := eval 100 track secondBoard
  have worked : result.isSome = true := by decide +kernel
  obtain ⟨⟨⟨middle,accepted⟩,trace⟩, evaluated⟩ := Option.isSome_iff_exists.mp worked
  have committed : result.map (fun r => r.1.2) = some true := by decide +kernel
  have isTrue : accepted = true := by simpa [evaluated] using committed
  subst accepted
  obtain ⟨labels, ran⟩ := eval_iff_exists_actions.mp evaluated
  have exit := track_completed firstScope (show Runs track secondBoard (middle,true) labels from ⟨100,trace,ran⟩)
  let moved (board : Board limits) := {board with pos := shift board.pos east.val}
  have visible : result.map (fun r => sees (moved (moved r.1.1)) InkMultiply.hasAccumulator) =
      some true := by decide +kernel
  refine ⟨⟨secondBoard,firstScope,leftVisible⟩, moved (moved middle),
    ⟨moved middle,⟨middle,exit,rfl⟩,rfl⟩,?_⟩
  simpa [evaluated] using visible

/-- Both calls use the practiced interleaved column. The two header copies remain charged. -/
theorem comparison_from_column {mastered : Code limits → Prop}
    (columnKnown : Available mastered col) : Achievable weights mastered program 317 105 := by
  have full : Completed program (display trackSpecimen) := by
    obtain ⟨out,acts,_,ran,_⟩ := solves_compareFraction trackSpecimen
    exact ⟨(out,true),acts,ran⟩
  obtain ⟨first,second⟩ := invokedTracks program full
  refine ⟨program, Equivalent.refl _, ?_⟩
  exact .sweep (.lookup (.lookup
    (trackStudy columnKnown first (.move (.move
      (trackStudy columnKnown second (.move (.move
        (.move (.move (.move (.move (.move (.move (.move .stop))))))))))))))) (InkDivide.derives_cold InkFractionOrder.compareRows _)

/-- Both genuine interleaved product tracks use the same mastered column. -/
theorem paired_products_from_column {mastered : Code limits → Prop}
    (columnKnown : Available mastered col) : Achievable weights mastered pairedProducts 157 14 := by
  have full : Completed pairedProducts (display trackSpecimen) := by
    obtain ⟨out,acts,ran,_⟩ := pairedProducts_runs trackSpecimen
    exact ⟨(out,true),acts,ran⟩
  obtain ⟨first,second⟩ := invokedTracks pairedProducts full
  refine ⟨pairedProducts,.refl _,?_⟩
  exact .sweep (.lookup (.lookup
    (trackStudy columnKnown first (.move (.move
      (trackStudy columnKnown second (.move (.move
        (.move (.move (.move (.move (.move (.move (.move .stop))))))))))))))) .stop

end Grade4.InkFractionCompare
