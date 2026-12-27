import InkFactors
import InkFactorsReadout
import InkTriangle
import InkDividePreparation

/-! Preparation of the factor search and primality search with real division reuse. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Grade4.InkFactors
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

private abbrev search (prime : Bool) : Code limits :=
  .sweep (.occupied unread) (searchStep prime) .stop

private def sampleBoard (prime : Bool) : Board limits :=
  if prime then displayPrime ⟨2,by decide⟩ else displayFactors ⟨1,by decide⟩

private theorem sample_run (prime : Bool) : Completed (search prime) (sampleBoard prime) := by
  have ran : (eval 400 (search prime) (sampleBoard prime)).isSome = true := by
    cases prime <;> decide +kernel
  obtain ⟨⟨result, trace⟩, execution⟩ := Option.isSome_iff_exists.mp ran
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp execution
  exact ⟨result, actions, ⟨400, trace, labelled⟩⟩

private theorem enters_search (prime : Bool) :
    ∃ board, SweepHead (Completed (search prime)) (.occupied unread) (searchStep prime) board ∧
      sees board (.occupied unread) = true := by
  refine ⟨sampleBoard prime, .entry (sample_run prime), ?_⟩
  cases prime <;> decide +kernel

private def reusedBodyPeak (prime : Bool) : Nat :=
  max (physicalPeak weights InkDivide.program) (coldCharge (afterDivision prime)).2

private theorem reuse_search {mastered : Code limits → Prop} (prime : Bool)
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered (search prime)
      (weights.tick * (test (.occupied unread) (searchStep prime)).ticks + weights.bind +
        (physicalWork weights InkDivide.program + (coldCharge (afterDivision prime)).1) +
        weights.tick * (resumeAt (.occupied unread) (searchStep prime)).ticks + 0)
      (max (weights.slot + weights.focus) (max (heldBodyPeak weights (searchStep prime) (reusedBodyPeak prime)) 0)) := by
  exact ⟨search prime, Equivalent.refl _,
    .sweep (.reuse (enters_search prime) known (derives_cold (afterDivision prime) _)) .stop⟩

/-- Cold preparation charges for the two search programs. -/
theorem factors_cold {mastered : Code limits → Prop} :
    Achievable weights mastered factorsProgram 1336 111 := by
  exact ⟨factorsProgram, Equivalent.refl _, derives_cold _ _⟩

theorem prime_cold {mastered : Code limits → Prop} :
    Achievable weights mastered primeProgram 1336 111 := by
  exact ⟨primeProgram, Equivalent.refl _, derives_cold _ _⟩

/-- The factor search uses the complete mastered division once per trial. -/
theorem factors_after_division {mastered : Code limits → Prop}
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered factorsProgram 962 107 := reuse_search false known

/-- The primality search uses the same division and stops on the first written nontrivial pair. -/
theorem prime_after_division {mastered : Code limits → Prop}
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered primeProgram 962 107 := reuse_search true known


private theorem completed_trial : Completed testTrial (sampleBoard false) := by
  have ran : (eval 400 testTrial (sampleBoard false)).isSome = true := by decide +kernel
  obtain ⟨⟨result, trace⟩, execution⟩ := Option.isSome_iff_exists.mp ran
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp execution
  exact ⟨result, actions, ⟨400, trace, labelled⟩⟩

/-- The shared trial is itself learned by calling the full division program. -/
theorem testTrial_after_division {mastered : Code limits → Prop} (known : Available mastered InkDivide.program) :
    Achievable weights mastered testTrial
      (physicalWork weights InkDivide.program + (coldCharge inspectTrial).1)
      (max (physicalPeak weights InkDivide.program) (coldCharge inspectTrial).2) :=
  ⟨testTrial, Equivalent.refl _,
    .reuse ⟨sampleBoard false, completed_trial⟩ known (derives_cold inspectTrial _)⟩

/-- Both search programs invoke the same mastered outcome-marking trial. -/
theorem search_after_testTrial {mastered : Code limits → Prop} (prime : Bool)
    (known : Available mastered testTrial) :
    Achievable weights mastered (search prime)
      (weights.tick * (test (.occupied unread) (searchStep prime)).ticks + weights.bind +
        (physicalWork weights testTrial + (coldCharge (afterTest prime)).1) +
        weights.tick * (resumeAt (.occupied unread) (searchStep prime)).ticks + 0)
      (max (weights.slot + weights.focus)
        (max (heldBodyPeak weights (searchStep prime)
          (max (physicalPeak weights testTrial) (coldCharge (afterTest prime)).2)) 0)) := by
  have invoked := enters_search prime
  have body := Derives.reuse invoked known (derives_cold (mastered := mastered) (afterTest prime) _)
  change Derives weights mastered _ (searchStep prime) _ _ at body
  exact ⟨search prime, Equivalent.refl _, .sweep body .stop⟩

theorem trial_after_division {mastered : Code limits → Prop}
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered testTrial 536 105 := testTrial_after_division known

theorem factors_after_trial {mastered : Code limits → Prop}
    (known : Available mastered testTrial) :
    Achievable weights mastered factorsProgram 755 29 := search_after_testTrial false known

theorem prime_after_trial {mastered : Code limits → Prop}
    (known : Available mastered testTrial) :
    Achievable weights mastered primeProgram 755 29 := search_after_testTrial true known

private abbrev backSensor : Sensor limits := .occupied (offset (-1) 0)
private abbrev rewindBody : Code limits := .move west .stop
private abbrev pairSensor : Sensor limits := .occupied (offset 0 (-2))
private abbrev signTable : Code limits := stampSign (offset (-1) 0) same

private theorem scan_scope {scope : Board limits → Prop} (input : Board limits) (width : Nat)
    (origin : scope input)
    (covered : ∀ i : Nat, i ≤ width →
      sees {input with pos := along input.pos west i} backSensor = decide (i < width)) :
    let last := {input with pos := along input.pos west width}
    SweepHead scope backSensor rewindBody last ∧ sees last backSensor = false := by
  have seen (i : Nat) (inside : i ≤ width) : SweepHead scope backSensor rewindBody
      {input with pos := along input.pos west i} := by
    induction i with
    | zero => simpa [along, shift] using SweepHead.entry (sensor := backSensor) (body := rewindBody) origin
    | succ i ih =>
      have active := covered i (by omega)
      have atHead := ih (by omega)
      have moved := walkBy_runs west 1 {input with pos := along input.pos west i}
      obtain ⟨next, actions, ran, ink, cursor⟩ := moved
      have atNext : next = {input with pos := along input.pos west (i+1)} := by
        cases next
        simp_all [along, shift, west]
        omega
      subst next
      exact .advance atHead (by simp [active, show i < width by omega]) ran
  exact ⟨seen width (by omega), by simp [covered]⟩

private abbrev trialScope := After (Completed testTrial) InkDivide.program
private abbrev signScope (board : Board limits) :=
  SweepHead trialScope backSensor rewindBody board ∧ sees board backSensor = false
private abbrev pairScope (board : Board limits) :=
  ∃ head, signScope head ∧
    (match signTable with | .inferAt table _ => fill table head | _ => none) = some board
private abbrev pairBodyScope (board : Board limits) :=
  SweepHead pairScope pairSensor comparePlace board ∧ sees board pairSensor = true

private theorem digit_head_value (digits : List Digit) :
    digits.head? = if digits.isEmpty then none else some (units (digitValue digits)) := by
  cases digits with
  | nil => rfl
  | cons first rest =>
    have val : units (digitValue (first::rest)) = first := by
      apply Fin.ext
      simp [units,digitValue,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt first.isLt]
    simp [val]

private theorem sum_supported :
    FullySupported (fun board => ∃ base, pairBodyScope base ∧ fill quotientComplementTable base = some board)
      quotientSumTable := by
  intro row member
  have canonical : row ∈ InkDecimal.pairTable.rows := member
  obtain ⟨a,b,rfl⟩ := InkDecimal.pair_mem.mp canonical
  let divisorDigit := InkFractionOrder.complementDigit b
  let trial := 10+divisorDigit.val
  let n := (10+a.val) * trial
  obtain ⟨cols, digits, ready, above, width, lhs, rhs, zero, spare⟩ := display_initialSearch n trial
  let input := InkGcd.displayOperands n trial
  have trialPos : 0 < trial := by dsimp [trial]; omega
  have fits : 10 * inputValue Prod.snd cols ≤ 10^cols.length := by
    rw [rhs]
    have h := Nat.mul_le_mul_right trial (show 1 ≤ 10+a.val by omega)
    rw [Nat.one_mul] at h
    exact Nat.le_trans (Nat.mul_le_mul_left 10 (show trial ≤ n+1 by dsimp [n]; omega)) spare
  obtain ⟨band, edge, first, y, result, quotient, division, final, edgePos, edgeInk, _, _,
    resultWidth, qWidth, divisor, equation, remainder, _, _, _⟩ :=
    longDivision_loaded input 0 cols digits ready width (by simpa [rhs] using trialPos) fits zero
  have original : Completed testTrial input := by
    obtain ⟨out, actions, _, _, _, _, ran, _⟩ :=
      testTrial_runs input 0 cols digits ready width (by simpa [rhs] using trialPos) fits zero
    exact ⟨(out,true), actions, ran⟩
  have atEdge : trialScope edge := ⟨input, first, original, division⟩
  have coverage (i : Nat) (within : i ≤ cols.length) :
      sees {edge with pos := along edge.pos west i} backSensor = decide (i < cols.length) := by
    change (edge.ink _).isSome = _
    have address : shift (along edge.pos west i) (offset (-1) 0).val =
        ((cols.length : Int)-(i : Int)-1,y) := by
      rw [edgePos, resultWidth]
      simp [along, shift, Int.sub_eq_add_neg, Int.add_assoc]
    rw [address, edgeInk]
    by_cases inside : i < cols.length
    · let j := cols.length-(i+1)
      have location : (cols.length : Int)-(i : Int)-1 = j := by dsimp [j]; omega
      have present : j < result.length := by dsimp [j]; omega
      rw [location]
      simp [show band.ink ((j : Int),y) = _ from final.remainder j,
        List.getElem?_eq_getElem present, inside]
    · have atLeft : (cols.length : Int)-(i : Int)-1 = -1 := by omega
      rw [atLeft]
      have blank : band.ink (-1,y) = none := final.flagMark
      simp [blank, inside]
  let head := {edge with pos := along edge.pos west cols.length}
  have headScope : signScope head := scan_scope edge cols.length atEdge coverage
  have here : head.pos = (0,y) := by simp [head, edgePos, resultWidth, along, shift]; omega
  let seeded := write head (offset (-1) 0) (glyph (by decide) same)
  have blank : sample head (offset (-1) 0) = none := by
    change head.ink (shift head.pos _) = none
    rw [here]
    simpa [shift, head, edgeInk, InkDecimal.read] using final.flagMark
  have seed : pairScope seeded := by
    obtain ⟨actions, ran⟩ := startSign_runs head blank
    have h : ∃ (table : Table limits), signTable = .inferAt table .stop := ⟨_,rfl⟩
    obtain ⟨table, h⟩ := h
    refine ⟨head, headScope, ?_⟩
    rw [h]
    obtain ⟨fuel, trace, solved⟩ := ran
    have e := eval_iff_exists_actions.mpr ⟨actions, solved⟩
    change eval fuel signTable head = some ((seeded,true),trace) at e
    rw [h] at e
    cases fuel with
    | zero => simp [eval] at e
    | succ fuel =>
      rw [eval] at e
      simp only [bind, Option.bind_eq_some_iff] at e
      obtain ⟨out, fills, rest⟩ := e
      cases fuel <;> simp [eval, pure] at rest
      obtain ⟨rfl, _⟩ := rest
      exact fills
  have divValue : inputValue Prod.snd result = trial := divisor.trans rhs
  have numeric : n = digitValue quotient * trial + inputValue Prod.fst result := by
    simpa [lhs, divValue] using equation
  have rem : inputValue Prod.fst result = 0 := by
    have mod' : n % trial = inputValue Prod.fst result := by
      rw [numeric, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by simpa [divValue] using remainder)]
    have exactDiv : n % trial = 0 := by simp [n]
    omega
  have qVal : digitValue quotient = 10+a.val := by
    rw [rem, Nat.add_zero] at numeric
    apply Nat.eq_of_mul_eq_mul_right trialPos
    exact numeric.symm
  have tVal : digitValue (result.map Prod.snd) = trial := by simpa [← inputValue_map] using divValue
  have firstQ : quotient[0]? = some a := by
    have nonempty : quotient ≠ [] := by intro h; simp [h, digitValue] at qVal; omega
    have h := digit_head_value quotient
    have aa : units (10+a.val) = a := by
      apply Fin.ext
      simp [units, Nat.mod_eq_of_lt a.isLt]
    rw [qVal,aa] at h
    cases quotient with
    | nil => contradiction
    | cons d ds => simpa using h
  have firstT : (result.map Prod.snd)[0]? = some divisorDigit := by
    have nonempty : result.map Prod.snd ≠ [] := by intro h; simp [h, digitValue] at tVal; omega
    have h := digit_head_value (result.map Prod.snd)
    have dd : units trial = divisorDigit := by
      apply Fin.ext
      simp [trial, units, Nat.mod_eq_of_lt divisorDigit.isLt]
    generalize heq : result.map Prod.snd = ds at h nonempty ⊢
    cases ds <;> simp_all
  have seedFrame (u v : Int) (away : (u,v) ≠ (-1,y)) :
      seeded.ink (u,v) = band.ink (u,v) := by
    change (write head (offset (-1) 0) (glyph (by decide) same)).ink (u,v) = _
    simp only [write, here, shift]
    simp [away, head, edgeInk]
  have position : seeded.pos = (0,y) := here
  have right : sample seeded (offset 0 (-2)) = some (digitGlyph divisorDigit) := by
    have d := final.divisor 0
    simp only [List.getElem?_map] at firstT
    rw [← Option.map_map, firstT] at d
    rw [sample, position]
    change seeded.ink (0,y + -2) = _
    rw [seedFrame _ _ (by simp)]
    simpa [InkDecimal.read, Int.sub_eq_add_neg] using d
  have left : sample seeded (offset (-2) 1) = some (digitGlyph a) := by
    have d := final.quotientTrack 0
    simp [firstQ, InkDecimal.read] at d
    rw [sample, position]
    change seeded.ink (-2,y+1) = _
    rw [seedFrame _ _ (by simp)]
    exact d
  let comp := write seeded (offset 1 (-4)) (digitGlyph b)
  have fresh : sample seeded (offset 1 (-4)) = none := by
    rw [sample, position]
    change seeded.ink (1,y + -4) = _
    rw [seedFrame _ _ (by simp)]
    simpa [InkDecimal.read, Int.sub_eq_add_neg] using
      final.blank 1 (y-4) (by omega) (by unfold BandSlots; omega)
  have copied : fill quotientComplementTable seeded = some comp := by
    have involution : InkFractionOrder.complementDigit divisorDigit = b := by
      apply Fin.ext
      have := b.isLt
      simp [divisorDigit, InkFractionOrder.complementDigit]
      omega
    have step := unary_fill (apply := InkFractionOrder.complementDigit)
      (a := divisorDigit) (table := quotientComplementTable) (board := seeded) rfl fresh
      (by simp [quotientComplementTable, InkMultiply.placeTable, List.mapM, List.mapM.loop,
        right, bind, Option.bind, pure])
    simpa [comp, involution, quotientComplementTable, InkMultiply.placeTable] using step
  have both : quotientSumTable.inputs.mapM (sample comp) = some [digitGlyph a,digitGlyph b] := by
    have l : sample comp (offset (-2) 1) = some (digitGlyph a) := by
      simpa [comp, sample, write, shift, position] using left
    have r : sample comp (offset 1 (-4)) = some (digitGlyph b) := by simp [comp, sample, write]
    simp [quotientSumTable, InkMultiply.placeTable, List.mapM, List.mapM.loop, l,r,
      bind, Option.bind, pure]
  have empty : sample comp (offset 0 (-4)) = none := by
    have h : seeded.ink (0,y + -4) = none := by
      rw [seedFrame _ _ (by simp)]
      simpa [InkDecimal.read, Int.sub_eq_add_neg] using
        final.blank 0 (y-4) (by omega) (by unfold BandSlots; omega)
    simp [comp, sample, write, shift, position, h]
  let total := glyph (by decide) (pairSum a b)
  let marked := write comp (offset 0 (-4)) total
  have added : fill quotientSumTable comp = some marked :=
    binary_fill (apply := pairSum) rfl empty both
  exact ⟨comp,marked,⟨seeded,⟨.entry seed,by simp [sees,right]⟩,copied⟩,
    both,added,by simp [marked,total,quotientSumTable,InkMultiply.placeTable,write,sample]⟩
private abbrev compareTail : Code limits :=
  match comparePlace with
  | .inferAt _ (.inferAt _ rest) => rest
  | _ => .stop

private abbrev inspectTail : Code limits :=
  match inspectTrial with
  | .sweep _ _ (.inferAt _ (.sweep _ _ rest)) => rest
  | _ => .stop


private theorem prepared_trial {mastered : Code limits → Prop}
    (divisionKnown : Available mastered InkDivide.program)
    (additionKnown : mastered InkTriangle.unorderedFacts) :
    Achievable weights mastered testTrial 438 25 := by
  have assembled : Assembly (TrainedLookup mastered)
      quotientSumTable.inputs.length quotientSumTable.rows 2 := by
    apply Ink.transfer InkTriangle.assemble_ordered
    intro table size known
    obtain ⟨other,same,nonempty,full,source,learned,equivalent⟩ := known
    rcases learned with absent | exactCode
    · exact absent.elim
    · exact .trained table size ⟨other,same,nonempty,full,source,exactCode ▸ additionKnown,equivalent⟩
  have compared : Derives weights mastered pairBodyScope comparePlace
      (weights.tick * (Ink.lookup quotientComplementTable).ticks + weights.bind * quotientComplementTable.rows.length +
        (weights.tick * (Ink.lookup quotientSumTable).ticks + weights.bind * 2 + (coldCharge compareTail).1))
      (max (weights.slot * (Ink.lookup quotientComplementTable).shared + weights.focus * quotientComplementTable.rows.length)
        (max (weights.slot * (Ink.lookup quotientSumTable).shared + weights.focus * 2) (coldCharge compareTail).2)) :=
    .lookup (Or.inl rfl) (.lookup (Or.inr ⟨sum_supported,assembled⟩) (derives_cold compareTail _))
  have derivation := Derives.reuse ⟨sampleBoard false, completed_trial⟩ divisionKnown
    (.sweep (.move .stop) (.lookup (Or.inl rfl) (.sweep compared (derives_cold inspectTail _))))
  exact ⟨testTrial, Equivalent.refl _, derivation⟩

/-- The common pair trial uses mastered division and the unordered addition
facts to assemble the oriented digit sum. -/
theorem trial_after_division_and_addition {mastered : Code limits → Prop}
    (divisionKnown : Available mastered InkDivide.program)
    (additionKnown : mastered InkTriangle.unorderedFacts) :
    Achievable weights mastered testTrial 438 25 := prepared_trial divisionKnown additionKnown
end Grade4.InkFactors
