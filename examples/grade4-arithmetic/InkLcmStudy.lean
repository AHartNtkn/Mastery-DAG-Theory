import InkLcmCorrect
import InkTriangle
import InkDividePreparation

/-! Preparation of the actual LCM comparison and advancing procedures. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Grade4.InkLcm
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (coldCharge derives_cold)
open InkDivide (cold_before_witness)

private theorem append_assoc (a b c : Code limits) :
    append (append a b) c = append a (append b c) := by
  induction a <;> simp [append, *]

private def scheduled (blocks : List (Code limits × Bool)) : Code limits :=
  blocks.foldr (fun entry code => append entry.1 code) .stop

private def cost (blocks : List (Code limits × Bool)) : Nat × Nat :=
  blocks.foldr (fun (code,reuse) totals =>
    let charge := if reuse then (physicalWork weights code,physicalPeak weights code) else coldCharge code
    (charge.1+totals.1,max charge.2 totals.2)) (0,0)

private theorem prepares {mastered : Code limits → Prop} (blocks : List (Code limits × Bool))
    (known : ∀ code, (code,true) ∈ blocks → Available mastered code)
    (scope : Board limits → Prop) (input output : Board limits) (actions : List (Action limits))
    (entered : scope input) (ran : Runs (scheduled blocks) input (output,true) actions) :
    Derives weights mastered scope (scheduled blocks) (cost blocks).1 (cost blocks).2 := by
  induction blocks generalizing scope input output actions with
  | nil => exact .stop
  | cons entry rest ih =>
    obtain ⟨front,reuse⟩ := entry
    change Runs (append front (scheduled rest)) input (output,true) actions at ran
    rcases runs_append.mp ran with declined | ⟨middle,first,later,firstRan,laterRan,_⟩
    · simp at declined
    · have tailKnown (code : Code limits) (member : (code,true) ∈ rest) :
          Available mastered code := known code (.tail _ member)
      cases reuse with
      | false =>
        have ⟨fuel, trace, checked⟩ := firstRan
        have evaluation := eval_iff_exists_actions.mpr ⟨first,checked⟩
        have proof := cold_before_witness front (scheduled rest) scope input middle fuel trace
          entered evaluation (cost rest).1 (cost rest).2
          (fun arrived actual => ih tailKnown arrived middle output later actual laterRan)
        exact proof
      | true =>
        have here : After scope front middle := ⟨input,first,entered,firstRan⟩
        have proof := Derives.reuse (show ∃ board, scope board from ⟨input,entered⟩)
          (known front (by simp)) (ih tailKnown _ middle output later here laterRan)
        exact proof

private theorem orderedAssembly {mastered : Code limits → Prop}
    (known : mastered InkTriangle.unorderedFacts) :
    Assembly (TrainedLookup mastered) 2 pairTable.rows 2 := by
  apply Ink.transfer InkTriangle.assemble_ordered
  intro table count supported
  obtain ⟨other,same,nonempty,full,source,learned,equivalent⟩ := supported
  rcases learned with impossible | learned
  · exact impossible.elim
  · exact .trained table count ⟨other,same,nonempty,full,source,learned ▸ known,equivalent⟩

private theorem add_supported : FullySupported (Completed addColumn) pairFacts := by
  intro row member
  have source : row ∈ pairTable.rows := member
  obtain ⟨a,d,rfl⟩ := pair_mem.mp source
  let b : Board limits := ⟨fun p => if p = (0,-4) then some (digitGlyph a)
    else if p = (0,-3) then some (digitGlyph d)
    else if p = (0,2) then some (carryGlyph 0) else none,(0,0)⟩
  have first : sample b base = some (digitGlyph a) := rfl
  have second : sample b multiple = some (digitGlyph d) := rfl
  obtain ⟨out,acts,ran,_,_,_,_,_⟩ := addColumn_runs b 0 0 a d 0 rfl first second rfl rfl rfl rfl rfl rfl
  let recorded := write b pair (glyph (by decide) (pairSum a d))
  have cues : pairFacts.inputs.mapM (sample b) = some [digitGlyph a,digitGlyph d] := rfl
  have stamped : fill pairFacts b = some recorded := binary_fill rfl rfl cues
  exact ⟨b,recorded,⟨(out,true),acts,ran⟩,cues,stamped,by simp [recorded,pairFacts,InkMultiply.placeTable,write,sample]⟩

/-- One column of the advancing list uses the ordinary triangular addition
facts. Copying the base, recording carry and walking remain charged. -/
theorem add_column_from_triangular {mastered : Code limits → Prop}
    (known : mastered InkTriangle.unorderedFacts) : Achievable weights mastered addColumn 111 41 := by
  refine ⟨_,.refl _,?_⟩
  exact .lookup (Or.inr ⟨add_supported,orderedAssembly known⟩)
    (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl)
      (.move (.move (.move (.move .stop))))))))

private def afterLookup (scope : Board limits → Prop) (table : Table limits) : Board limits → Prop :=
  fun board => ∃ prior, scope prior ∧ fill table prior = some board

private def compareScope : Board limits → Prop :=
  fun board => SweepHead (afterLookup (Completed compareBand) compareSeed)
    (.occupied multiple) InkFractionOrder.compareColumn board ∧ sees board (.occupied multiple) = true

private theorem compare_supported :
    FullySupported (afterLookup compareScope InkFractionOrder.complementFacts) InkFractionOrder.sumFacts := by
  intro row member
  have src : row ∈ pairTable.rows := member
  obtain ⟨a,d,rfl⟩ := pair_mem.mp src
  let left := 10+a.val
  let right := 19-d.val
  let input : GcdLcmInput := (⟨left,by unfold left; omega⟩,⟨right,by
    have := d.isLt; unfold right; omega⟩)
  let start := display input
  let w := worksheetWidth left right
  have width : 0 < w := by have := InkMultiply.width_pos left; unfold w worksheetWidth; omega
  have leftFits : left < 10^w := Nat.lt_of_lt_of_le (InkMultiply.width_bound left)
    (Nat.pow_le_pow_right (by decide) (by unfold w worksheetWidth; omega))
  have rightFits : right < 10^w := Nat.lt_of_lt_of_le (InkMultiply.width_bound right)
    (Nat.pow_le_pow_right (by decide) (by unfold w worksheetWidth; omega))
  have ready : BandReady start 0 w left right left right := initialRows input
  obtain ⟨out,acts,_,ran,_,_,_,_,_⟩ := compareBand_runs ready leftFits rightFits
  let seeded := write start order (digitGlyph 1)
  have blank : sample start order = none := by
    simpa [sample,shift,InkDecimal.read,ready.cursor] using ready.clear 0 (-2) (by omega)
  have seedFill : fill compareSeed start = some seeded := seed_probe rfl rfl blank
  have inCompare : afterLookup (Completed compareBand) compareSeed seeded :=
    ⟨start,⟨(out,true),acts,ran⟩,seedFill⟩
  have aValue : units left = a := by
    apply Fin.ext
    simp [left,units,Nat.mod_eq_of_lt a.isLt]
  have dValue : units right = InkFractionOrder.complementDigit d := by
    apply Fin.ext
    have := d.isLt
    have eq : right = 10+(9-d.val) := by unfold right; omega
    simp [eq,units,InkFractionOrder.complementDigit,Nat.mod_eq_of_lt (show 9-d.val < 10 by omega)]
  have leftView : sample seeded multiple = some (digitGlyph a) := by
    simpa [InkMultiply.digitAt_zero,sideX,seeded,write,sample,shift,ready.cursor,InkDecimal.read,width,aValue] using
      ready.visible.multiples false 0 (by omega)
  have rightView : sample seeded InkFractionOrder.rightDigit =
      some (digitGlyph (InkFractionOrder.complementDigit d)) := by
    simpa [InkMultiply.digitAt_zero,sideX,seeded,write,sample,shift,ready.cursor,InkDecimal.read,width,dValue] using
      ready.visible.multiples true 0 (by omega)
  have compFresh : sample seeded InkFractionOrder.complementPort = none := by
    simpa [seeded,write,sample,shift,ready.cursor,InkDecimal.read] using ready.clear 1 (-1) (by omega)
  have sumFresh : sample seeded InkFractionOrder.sumPort = none := by
    simpa [seeded,write,sample,shift,ready.cursor,InkDecimal.read] using ready.clear 0 (-1) (by omega)
  have restores : InkFractionOrder.complementDigit (InkFractionOrder.complementDigit d) = d := by
    apply Fin.ext
    have := d.isLt
    simp [InkFractionOrder.complementDigit]
    omega
  let complemented := write seeded InkFractionOrder.complementPort (digitGlyph d)
  have complementFill : fill InkFractionOrder.complementFacts seeded = some complemented := by
    have filled := unary_fill (apply := InkFractionOrder.complementDigit)
      (a := InkFractionOrder.complementDigit d) (table := InkFractionOrder.complementFacts) (board := seeded)
      rfl (by simpa [InkFractionOrder.complementFacts] using compFresh)
      (by simp [InkFractionOrder.complementFacts,List.mapM,List.mapM.loop,bind,Option.bind,pure,rightView])
    simpa [InkFractionOrder.complementFacts,restores,complemented] using filled
  have position : seeded.pos = (0,0) := ready.cursor
  have left' : sample complemented multiple = some (digitGlyph a) := by
    simpa [complemented,write,sample,shift,position] using leftView
  have right' : sample complemented InkFractionOrder.complementPort = some (digitGlyph d) := by
    simp [complemented,write,sample]
  have empty' : sample complemented InkFractionOrder.sumPort = none := by
    simpa [complemented,write,sample,shift,position] using sumFresh
  have cues : InkFractionOrder.sumFacts.inputs.mapM (sample complemented) = some [digitGlyph a,digitGlyph d] := by
    simp [InkFractionOrder.sumFacts,InkMultiply.placeTable,List.mapM,List.mapM.loop,bind,Option.bind,pure,left',right']
  let recorded := write complemented InkFractionOrder.sumPort (glyph (by decide) (pairSum a d))
  have filled : fill InkFractionOrder.sumFacts complemented = some recorded := binary_fill rfl empty' cues
  exact ⟨complemented,recorded,⟨seeded,⟨.entry inCompare,by simp [sees,leftView]⟩,complementFill⟩,
    cues,filled,by simp [recorded,InkFractionOrder.sumFacts,InkMultiply.placeTable,write,sample]⟩

/-- The comparison uses the same complement and triangular sum bindings as
the checked fraction comparison. -/
theorem comparison_from_triangular {mastered : Code limits → Prop}
    (known : mastered InkTriangle.unorderedFacts) : Achievable weights mastered compareBand 65 23 := by
  refine ⟨_,.refl _,?_⟩
  exact .lookup (Or.inl rfl)
    (.sweep (.lookup (Or.inl rfl) (.lookup (Or.inr ⟨compare_supported,orderedAssembly known⟩)
      (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.move (.move (.move (.move .stop)))))))) .stop)


private def laneSpecimen : GcdLcmInput := (⟨1,by decide⟩,⟨2,by decide⟩)

/-- Beginning with the prepared addition column, study a single addition sweep
and the return to its first digit. -/
theorem advancing_lane_from_column {mastered : Code limits → Prop}
    (known : Available mastered addColumn) : Achievable weights mastered (lane true) 36 5 := by
  let start := display laneSpecimen
  let w := worksheetWidth 1 2
  have ready : BandReady start 0 w 1 2 1 2 := initialRows laneSpecimen
  obtain ⟨out,acts,ran,_,_,_,_⟩ :=
    lane_runs true start 0 0 w 1 1 rfl
      (fun i inside => by simpa [sideX,inside] using ready.visible.bases false i (by omega))
      (fun i inside => ready.visible.multiples false i inside)
      (ready.visible.leftMargin false)
      (fun x y used => by
        have above := laneBounds _ _ _ _ _ used
        exact ready.clear x y (by omega))
  let seeded := write start carry (carryGlyph 0)
  have wrote : fill carrySeed start = some seeded := seed_probe rfl rfl (by decide +kernel)
  let scope := afterLookup (Completed (lane true)) carrySeed
  have atSeed : scope seeded := ⟨start,⟨(out,true),acts,ran⟩,wrote⟩
  have seen : sees seeded (.occupied multiple) = true := by decide +kernel
  refine ⟨_,.refl _,?_⟩
  exact .lookup (Or.inl rfl)
    (.sweep (.reuse ⟨seeded,⟨.entry atSeed,seen⟩⟩ known .stop) (derives_cold retreat _))

def advanceBlocks (adv : Bool) : List (Code limits × Bool) :=
  [(retreat,false),(lane adv,adv),(InkDivide.walkBy east 2,false),
    (lane (!adv),!adv),(InkDivide.walkBy west 2,false),(climb 7,false)]

private theorem advanceShape (adv : Bool) : scheduled (advanceBlocks adv) = update adv := by
  rfl

private theorem update_from_lane_at {mastered : Code limits → Prop}
    (known : Available mastered (lane true)) (adv : Bool)
    (scope : Board limits → Prop) (input out : Board limits) (acts : List (Action limits))
    (entry : scope input) (ran : Runs (update adv) input (out,true) acts) :
    Derives weights mastered scope (update adv) (cost (advanceBlocks adv)).1 (cost (advanceBlocks adv)).2 := by
  have available (part : Code limits) (member : (part,true) ∈ advanceBlocks adv) :
      Available mastered part := by
    cases adv <;>
      simp [advanceBlocks] at member <;>
      exact member ▸ known
  exact advanceShape adv ▸ prepares (advanceBlocks adv) available scope input out acts entry
    (by rwa [advanceShape])

private abbrev entrySensor : Sensor limits := .occupied base
private abbrev less : Sensor limits := .isGlyph order (digitGlyph 0)
private abbrev greater : Sensor limits := .isGlyph order (digitGlyph 2)

private def bandScope : Board limits → Prop :=
  fun b => SweepHead (Completed program) entrySensor band b ∧ sees b entrySensor = true

private def afterCompare : Board limits → Prop := After bandScope compareBand
private def leftScope : Board limits → Prop :=
  fun b => SweepHead afterCompare less (update true) b ∧ sees b less = true
private def afterLeft : Board limits → Prop :=
  fun b => SweepHead afterCompare less (update true) b ∧ sees b less = false
private def rightScope : Board limits → Prop :=
  fun b => SweepHead afterLeft greater (update false) b ∧ sees b greater = true

private theorem branch_witness (adv : Bool) :
    ∃ input out actions, Runs (update adv) input (out,true) actions ∧
      (if adv then leftScope else rightScope) input := by
  let input : GcdLcmInput := if adv then laneSpecimen else (laneSpecimen.2,laneSpecimen.1)
  let a := input.1.val
  let d := input.2.val
  let w := worksheetWidth a d
  let shown := display input
  have aFits : a < 10^w := Nat.lt_of_lt_of_le (InkMultiply.width_bound a)
    (Nat.pow_le_pow_right (by decide) (by unfold w worksheetWidth; omega))
  have dFits : d < 10^w := Nat.lt_of_lt_of_le (InkMultiply.width_bound d)
    (Nat.pow_le_pow_right (by decide) (by unfold w worksheetWidth; omega))
  have whole : Completed program shown := by
    obtain ⟨out,acts,_,ran,_,_,_⟩ := solves_lcm input
    exact ⟨(out,true),acts,ran⟩
  have entry : sees shown entrySensor = true := by cases adv <;> decide +kernel
  have start : bandScope shown := ⟨.entry whole,entry⟩
  obtain ⟨mid,front,marker,compared,pos,ink,decoded,rows,space⟩ :=
    compareBand_runs (initialRows input) aFits dFits
  obtain ⟨next,actions,ran,_⟩ := update_runs adv mid 0 w a d a d pos rows space
  have ready : afterCompare mid := ⟨shown,front,start,compared⟩
  have visible : sample mid order = some (glyph (by decide) marker) := by
    simpa [sample,shift,pos,InkDecimal.read] using ink
  cases h : adv
  · have high : InkFractionOrder.decode marker = .gt := by
      rw [decoded]
      change compare a d = .gt
      have x : a = 2 := by simp [a,input,h,laneSpecimen]
      have y : d = 1 := by simp [d,input,h,laneSpecimen]
      rw [x,y]
      decide
    have markTwo : marker = 2 := (show ∀ m : InkFractionOrder.OrderMark,
        InkFractionOrder.decode m = .gt → m = 2 by decide) marker high
    have off : sees mid less = false := by simp [sees,visible,markTwo] <;> decide
    have on : sees mid greater = true := by simp [sees,visible,markTwo] <;> decide
    exact ⟨mid,next,actions,by simpa [h] using ran,⟨.entry ⟨.entry ready,off⟩,on⟩⟩
  · have low : InkFractionOrder.decode marker = .lt := by
      rw [decoded]
      change compare a d = .lt
      have x : a = 1 := by simp [a,input,h,laneSpecimen]
      have y : d = 2 := by simp [d,input,h,laneSpecimen]
      rw [x,y]
      decide
    have markZero : marker = 0 := (show ∀ m : InkFractionOrder.OrderMark,
        InkFractionOrder.decode m = .lt → m = 0 by decide) marker low
    have on : sees mid less = true := by simp [sees,visible,markZero] <;> decide
    exact ⟨mid,next,actions,by simpa [h] using ran,⟨.entry ready,on⟩⟩

/-- The complete repeated procedure uses the prepared comparator and advancing
lane. Both direction switches and the copied lane are charged in the target. -/
theorem lcm_after_compare_and_lane {mastered : Code limits → Prop}
    (compareKnown : Available mastered compareBand) (laneKnown : Available mastered (lane true)) :
    Achievable weights mastered program 223 18 := by
  let input := display laneSpecimen
  have finished : Completed program input := by
    obtain ⟨out,acts,_,ran,_,_,_⟩ := solves_lcm laneSpecimen
    exact ⟨(out,true),acts,ran⟩
  have invoked : ∃ b, bandScope b := ⟨input,.entry finished,by decide +kernel⟩
  obtain ⟨ls,lo,la,lr,le⟩ := branch_witness true
  obtain ⟨rs,ro,ra,rr,re⟩ := branch_witness false
  have leftStudy := update_from_lane_at laneKnown true leftScope ls lo la le lr
  have rightStudy := update_from_lane_at laneKnown false rightScope rs ro ra re rr
  refine ⟨program,.refl _,?_⟩
  exact .sweep (.reuse invoked compareKnown (.sweep leftStudy (.sweep rightStudy .stop))) .stop

/-- Direct study of the same outline prices every displayed lookup separately. -/
theorem lcm_cold {mastered : Code limits → Prop} :
    Achievable weights mastered program 745 109 :=
  ⟨program,.refl _,derives_cold program _⟩

end Grade4.InkLcm
