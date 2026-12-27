import InkFractionCompare
import InkMultiplyStudy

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

private def afterLookup (scope : Board limits → Prop) (table : Table limits) : Board limits → Prop :=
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

private abbrev comparisonScope := afterSweep (Completed program) head twoProductsBand

private theorem sum_supported :
    FullySupported
      (afterLookup (fun board => SweepHead comparisonScope (.occupied InkFractionOrder.leftDigit)
        InkFractionOrder.compareColumn board ∧ sees board (.occupied InkFractionOrder.leftDigit) = true)
        InkFractionOrder.complementFacts) InkFractionOrder.sumFacts := by
  intro row member
  have member' : row ∈ InkDecimal.pairTable.rows := member
  obtain ⟨a,b,rfl⟩ := InkDecimal.pair_mem.mp member'
  let input : FractionForm × FractionForm := (⟨a.val,1,by decide⟩,⟨9-b.val,1,by decide⟩)
  obtain ⟨out, actions, _, ran, _, _, products, front, computed, cursor, left, right, fresh, sumFresh⟩ :=
    solves_with_products input
  have atCompare : comparisonScope products :=
    sweepExit (.entry ⟨(out,true),actions,ran⟩) computed
  have b' : InkFractionOrder.complementDigit b = InkDecimal.units (9-b.val) := by
    apply Fin.ext
    have := b.isLt
    simp [InkFractionOrder.complementDigit, InkDecimal.units, Nat.mod_eq_of_lt (show 9-b.val < 10 by omega)]
  have leftSample : sample products InkFractionOrder.leftDigit = some (InkDecimal.digitGlyph a) := by
    have aa : InkDecimal.units a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simpa [input, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg, aa] using left
  have rightSample : sample products InkFractionOrder.rightDigit =
      some (InkDecimal.digitGlyph (InkFractionOrder.complementDigit b)) := by
    simpa [input, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg, b'] using right
  let comp := InkDecimal.write products InkFractionOrder.complementPort (InkDecimal.digitGlyph b)
  have copied : fill InkFractionOrder.complementFacts products = some comp := by
    have involution : InkFractionOrder.complementDigit (InkFractionOrder.complementDigit b) = b := by
      apply Fin.ext
      have := b.isLt
      simp [InkFractionOrder.complementDigit]
      omega
    have ran := InkDecimal.unary_fill (apply := InkFractionOrder.complementDigit)
      (a := InkFractionOrder.complementDigit b) (table := InkFractionOrder.complementFacts) (board := products) rfl
      (by simpa [InkFractionOrder.complementFacts, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using fresh)
      (by simp [InkFractionOrder.complementFacts, List.mapM, List.mapM.loop, rightSample, bind, Option.bind, pure])
    simpa [comp, involution, InkFractionOrder.complementFacts] using ran
  have both : InkFractionOrder.sumFacts.inputs.mapM (sample comp) =
      some [InkDecimal.digitGlyph a,InkDecimal.digitGlyph b] := by
    have l : sample comp InkFractionOrder.leftDigit = some (InkDecimal.digitGlyph a) := by
      simpa [comp, sample, InkDecimal.write, shift, cursor] using leftSample
    have r : sample comp InkFractionOrder.complementPort = some (InkDecimal.digitGlyph b) := by
      simp [comp, sample, InkDecimal.write]
    simp [InkFractionOrder.sumFacts, InkMultiply.placeTable, List.mapM, List.mapM.loop, l,r, bind, Option.bind, pure]
  let total := InkDecimal.glyph (by decide) (InkDecimal.pairSum a b)
  let marked := InkDecimal.write comp InkFractionOrder.sumPort total
  have empty : sample comp InkFractionOrder.sumPort = none := by
    simpa [comp, InkDecimal.write, sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using sumFresh
  have added : fill InkFractionOrder.sumFacts comp = some marked :=
    InkDecimal.binary_fill (apply := InkDecimal.pairSum) rfl empty both
  refine ⟨comp,marked,⟨products,⟨.entry atCompare,by simp [sees,leftSample]⟩,copied⟩,both,added,?_⟩
  simp [marked, total, InkFractionOrder.sumFacts, InkMultiply.placeTable, InkDecimal.write, sample]

private theorem compare_study {mastered : Code limits → Prop}
    (assembly : Assembly (TrainedLookup mastered) 2 InkDecimal.pairTable.rows 2) :
    Derives weights mastered comparisonScope InkFractionOrder.compareRows 62 23 :=
  .sweep (.lookup (Or.inl rfl) (.lookup (Or.inr ⟨sum_supported,assembly⟩)
    (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.move (.move (.move (.move .stop)))))))) .stop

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
    (columnKnown : Available mastered col)
    (additionKnown : mastered InkTriangle.unorderedFacts) : Achievable weights mastered program 219 23 := by
  have full : Completed program (display trackSpecimen) := by
    obtain ⟨out,acts,_,ran,_⟩ := solves_compareFraction trackSpecimen
    exact ⟨(out,true),acts,ran⟩
  obtain ⟨first,second⟩ := invokedTracks program full
  have assembled : Assembly (TrainedLookup mastered) 2 InkDecimal.pairTable.rows 2 := by
    apply Ink.transfer InkTriangle.assemble_ordered
    intro table size known
    obtain ⟨other,same,nonempty,full,source,learned,equivalent⟩ := known
    rcases learned with absent | exactCode
    · exact absent.elim
    · exact .trained table size ⟨other,same,nonempty,full,source,exactCode ▸ additionKnown,equivalent⟩
  refine ⟨program, Equivalent.refl _, ?_⟩
  exact .sweep (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
    (trackStudy columnKnown first (.move (.move
      (trackStudy columnKnown second (.move (.move
        (.move (.move (.move (.move (.move (.move (.move .stop))))))))))))))) (compare_study assembled)

/-- Both genuine interleaved product tracks use the same mastered column. -/
theorem paired_products_from_column {mastered : Code limits → Prop}
    (columnKnown : Available mastered col) : Achievable weights mastered pairedProducts 157 14 := by
  have full : Completed pairedProducts (display trackSpecimen) := by
    obtain ⟨out,acts,ran,_⟩ := pairedProducts_runs trackSpecimen
    exact ⟨(out,true),acts,ran⟩
  obtain ⟨first,second⟩ := invokedTracks pairedProducts full
  refine ⟨pairedProducts,.refl _,?_⟩
  exact .sweep (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
    (trackStudy columnKnown first (.move (.move
      (trackStudy columnKnown second (.move (.move
        (.move (.move (.move (.move (.move (.move (.move .stop))))))))))))))) .stop

end Grade4.InkFractionCompare
