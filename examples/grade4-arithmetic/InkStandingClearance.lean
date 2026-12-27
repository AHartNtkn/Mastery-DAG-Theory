import InkStandingJoint
import InkStandingClearanceBounds

/-! Worksheet accesses separated from the printed operation field. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Procedure

private theorem below_header {start p : Site} (lower : p.2 ≤ start.2 + 4) :
    worksheetCells start p := by
  constructor <;> intro same <;> have height := congrArg Prod.snd same <;>
    simp only [firstSite, secondSite, shift] at height <;> omega

private theorem boundedWorksheet (tag : Tag) (input : Joint.Input tag)
    (bounds : verticalBounds (Joint.program tag) = some (0, 4)) :
    ∃ output actions, Runs (Joint.program tag) (Joint.display tag input) (output,true) actions ∧
      confines (worksheetCells (Joint.display tag input).pos) (Joint.display tag input).pos actions := by
  obtain ⟨output, trace, ⟨fuel, evaluated⟩, _⟩ := Joint.program_runs tag input
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp evaluated
  have ran : Runs (Joint.program tag) (Joint.display tag input) (output,true) actions :=
    ⟨fuel, trace, labelled⟩
  exact ⟨output, actions, ran, confines_mono (fun _ => below_header) (confines_below bounds ran)⟩

theorem addition_clearance (input : Joint.Input .add) :
    ∃ output actions, Runs (Joint.program .add) (Joint.display .add input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .add input).pos) (Joint.display .add input).pos actions :=
  boundedWorksheet .add input (by decide +kernel)

theorem subtraction_clearance (input : Joint.Input .subtract) :
    ∃ output actions, Runs (Joint.program .subtract) (Joint.display .subtract input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .subtract input).pos) (Joint.display .subtract input).pos actions :=
  boundedWorksheet .subtract input (by decide +kernel)

theorem comparison_clearance (input : Joint.Input .compare) :
    ∃ output actions, Runs (Joint.program .compare) (Joint.display .compare input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .compare input).pos) (Joint.display .compare input).pos actions :=
  boundedWorksheet .compare input (by decide +kernel)

theorem place_value_clearance (input : Joint.Input .placeValue) :
    ∃ output actions, Runs (Joint.program .placeValue) (Joint.display .placeValue input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .placeValue input).pos) (Joint.display .placeValue input).pos actions :=
  boundedWorksheet .placeValue input (by decide +kernel)

theorem fraction_to_decimal_clearance (input : Joint.Input .fractionToDecimal) :
    ∃ output actions, Runs (Joint.program .fractionToDecimal) (Joint.display .fractionToDecimal input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .fractionToDecimal input).pos) (Joint.display .fractionToDecimal input).pos actions :=
  boundedWorksheet .fractionToDecimal input (by decide +kernel)

theorem rounding_clearance (input : Joint.Input .roundToPlace) :
    ∃ output actions, Runs (Joint.program .roundToPlace) (Joint.display .roundToPlace input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .roundToPlace input).pos) (Joint.display .roundToPlace input).pos actions :=
  boundedWorksheet .roundToPlace input (by decide +kernel)

private theorem divisionWorksheet (input : DivmodInput) :
    ∃ output actions, Runs InkDivide.program (InkDivide.display input) (output,true) actions ∧
      confines (worksheetCells (InkDivide.display input).pos) (InkDivide.display input).pos actions := by
  obtain ⟨output, actions, ran, safe⟩ := InkDivide.display_confined_runs input
  refine ⟨output, actions, ran, confines_mono ?_ safe⟩
  rintro ⟨x,y⟩ ⟨_,_, east | low⟩
  all_goals
    change worksheetCells (0,0) (x,y)
    unfold worksheetCells firstSite secondSite
    simp only [shift, Int.zero_add]
    constructor <;> intro eq
  · have := congrArg Prod.fst eq
    simp at this
    omega
  · have := congrArg Prod.fst eq
    simp at this
    omega
  · have := congrArg Prod.snd eq
    simp at this
    omega
  · have := congrArg Prod.snd eq
    simp at this
    omega

theorem divmod_clearance (input : Joint.Input .divmod) :
    ∃ output actions, Runs (Joint.program .divmod) (Joint.display .divmod input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .divmod input).pos) (Joint.display .divmod input).pos actions :=
  divisionWorksheet input

theorem improper_to_mixed_clearance (input : Joint.Input .improperToMixed) :
    ∃ output actions, Runs (Joint.program .improperToMixed) (Joint.display .improperToMixed input) (output,true) actions ∧
      confines (worksheetCells (Joint.display .improperToMixed input).pos) (Joint.display .improperToMixed input).pos actions :=
  divisionWorksheet (InkDivide.asDivisionInput input)

private theorem printed_read (tag : Tag) (old : Board limits) (u v : Int)
    (within : worksheetCells old.pos (u,v)) :
    InkDecimal.read (printedBody tag old) u v = InkDecimal.read old u v := by
  simp [InkDecimal.read, printedBody, within.1, within.2]

private theorem erased_read (board : Board limits) (u v : Int)
    (within : worksheetCells (0,0) (u,v)) :
    InkDecimal.read (eraseHeader (0,0) board) u v = InkDecimal.read board u v := by
  simp [InkDecimal.read, eraseHeader, within]

private theorem east_header (u v : Int) (east : -4 ≤ u) : worksheetCells (0,0) (u,v) := by
  constructor <;> intro same <;> have x := congrArg Prod.fst same <;>
    simp [firstSite, secondSite, shift] at x <;> omega

theorem fraction_comparison_with_header (input : Joint.Input .compareFraction) :
    ∃ out actions answer,
      Runs InkFractionCompare.program (printedBody .compareFraction (Joint.display .compareFraction input))
        (out,true) actions ∧ InkFractionCompare.readout out = some answer ∧ compareFractionCorrect input answer := by
  let printed := printedBody .compareFraction (Joint.display .compareFraction input)
  have onSheet : InkFractionCompare.OnWorksheet input printed := by
    intro u v left _ _ _
    exact printed_read .compareFraction (Joint.display .compareFraction input) u v (east_header u v left)
  obtain ⟨out, actions, answer, ran, read, correct, _⟩ :=
    InkFractionCompare.solves_with_products_on_worksheet input printed rfl onSheet
  exact ⟨out, actions, answer, ran, read, correct⟩

theorem lcm_with_header (input : Joint.Input .lcm) :
    ∃ out actions answer,
      Runs InkLcm.program (printedBody .lcm (Joint.display .lcm input)) (out,true) actions ∧
      InkLcm.readout out = some answer ∧ lcmCorrect input answer := by
  let printed := printedBody .lcm (Joint.display .lcm input)
  have workspace : ∀ u v : Int, -4 ≤ u →
      InkDecimal.read printed u v = InkDecimal.read (InkLcm.display input) u v := by
    intro u v east
    exact printed_read .lcm (Joint.display .lcm input) u v (east_header u v east)
  obtain ⟨out, actions, answer, ran, decoded, correct, _⟩ :=
    InkLcm.solves_lcm_on_worksheet input printed rfl workspace
  exact ⟨out, actions, answer, ran, decoded, correct⟩

private theorem prime_factor_workspace {tag : Tag} (old : Board limits) (cursor : old.pos = (0,0)) :
    ∀ u v : Int, v ≤ 4 ∨ (u,v) = (0,7) →
      InkDecimal.read (printedBody tag old) u v = InkDecimal.read old u v := by
  intro u v allowed
  apply printed_read
  rw [cursor]
  rcases allowed with low | atRail
  · exact below_header (by simpa using low)
  · rw [atRail]
    exact east_header 0 7 (by omega)

theorem gcd_with_header (input : Joint.Input .gcd) :
    ∃ out actions answer,
      Runs InkGcd.program (printedBody .gcd (Joint.display .gcd input)) (out,true) actions ∧
      InkGcd.readout out = some answer ∧ gcdCorrect input answer := by
  exact InkGcd.gcd_runs_on_worksheet input _ rfl
    (fun u v low => prime_factor_workspace _ rfl u v (.inl low))

theorem factors_with_header (input : Joint.Input .factors) :
    ∃ out actions answer,
      Runs InkFactors.factorsProgram (printedBody .factors (Joint.display .factors input)) (out,true) actions ∧
      InkFactors.readFactors out = some answer ∧ factorsCorrect input answer := by
  exact InkFactors.solves_factors_on_worksheet input _ rfl (prime_factor_workspace _ rfl)

theorem prime_with_header (input : Joint.Input .isPrime) :
    ∃ out actions answer,
      Runs InkFactors.primeProgram (printedBody .isPrime (Joint.display .isPrime input)) (out,true) actions ∧
      InkFactors.readPrime out = some answer ∧ isPrimeCorrect input answer := by
  exact InkFactors.solves_is_prime_on_worksheet input _ rfl (prime_factor_workspace _ rfl)

private theorem gcd_readout_erased (out : Board limits) :
    InkGcd.readout (eraseHeader (0,0) out) = InkGcd.readout out := by
  by_cases low : out.pos.2 < 0
  · have atRow (x : Int) : InkDecimal.read (eraseHeader (0,0) out) x out.pos.2 =
        InkDecimal.read out x out.pos.2 := erased_read _ _ _ (below_header (by simp; omega))
    have digits (n : Nat) (x : Int) :
        InkGcd.readDigits (eraseHeader (0,0) out) x out.pos.2 n =
          InkGcd.readDigits out x out.pos.2 n := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => simp [InkGcd.readDigits, atRow, ih]
    have cursor : (eraseHeader (0,0) out).pos = out.pos := rfl
    simp [InkGcd.readout, InkGcd.readDigitsResult, cursor, atRow, digits]
  · simp [InkGcd.readout, eraseHeader, low, guard, bind, Option.bind] <;> rfl

private theorem prime_readout_erased (out : Board limits) :
    InkFactors.readPrime (eraseHeader (0,0) out) = InkFactors.readPrime out := by
  have mark := erased_read out (-1) (out.pos.2+3) (east_header _ _ (by omega))
  simp only [InkFactors.readPrime]
  change (do
    guard (out.pos.1 = 0 ∧ out.pos.2 < 0)
    let mark ← InkDecimal.read (eraseHeader (0,0) out) (-1) (out.pos.2+3)
    if mark = InkFactors.outcomeGlyph 0 then some true
    else if mark = InkFactors.outcomeGlyph 2 ∨ mark = InkFactors.outcomeGlyph 3 then some false
    else none) = _
  rw [mark]

private theorem factors_readout_erased (out : Board limits) :
    InkFactors.readFactors (eraseHeader (0,0) out) = InkFactors.readFactors out := by
  have mark := erased_read out (-1) (out.pos.2+3) (east_header _ _ (by omega))
  have pairs (steps depth : Nat) (y : Int) (top : y ≤ 0) :
      InkFactors.readPairs (eraseHeader (0,0) out) y depth steps =
        InkFactors.readPairs out y depth steps := by
    induction steps generalizing y with
    | zero => rfl
    | succ n ih =>
      have topRow : InkFactors.readPairAt (eraseHeader (0,0) out) y depth =
          InkFactors.readPairAt out y depth :=
        InkFactors.readPairAt_congr out _ y depth (fun u v rows =>
          erased_read _ _ _ (below_header (by rcases rows with rfl | rfl | rfl <;> simp <;> omega)))
      simp [InkFactors.readPairs, topRow, ih (y-1) (by omega)]
  simp only [InkFactors.readFactors]
  change (do
    guard (out.pos.1 = 0 ∧ out.pos.2 < 0)
    let last ← InkDecimal.read (eraseHeader (0,0) out) (-1) (out.pos.2+3)
    guard (last = InkFactors.outcomeGlyph 0 ∨ last = InkFactors.outcomeGlyph 2)
    let depth := (-out.pos.2).toNat
    let (front, partners) ← InkFactors.readPairs (eraseHeader (0,0) out) 0 depth (depth+1)
    return front ++ partners) = _
  have pairStep := pairs ((-out.pos.2).toNat + 1) (-out.pos.2).toNat 0 (by omega)
  simp only [mark, pairStep]

private theorem lcm_readout_erased (out : Board limits) :
    InkLcm.readout (eraseHeader (0,0) out) = InkLcm.readout out := by
  have readEast (u v : Int) (east : 0 ≤ u) :
      InkDecimal.read (eraseHeader (0,0) out) u v = InkDecimal.read out u v :=
    erased_read _ _ _ (east_header _ _ (by omega))
  have digits (n : Nat) (u v : Int) (east : 0 ≤ u) :
      InkLcm.readDigits (eraseHeader (0,0) out) u v n =
        InkLcm.readDigits out u v n := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      have tail := ih (u+4) (by omega)
      simp only [InkLcm.readDigits, readEast _ _ east, tail]
  cases place : out.pos with
  | mk x y =>
    have erasedPlace : (eraseHeader (0,0) out).pos = (x,y) := place
    by_cases east : 0 < x
    · have atEnd (v : Int) := readEast x v (by omega)
      simp [InkLcm.readout, place, erasedPlace, digits _ 0 _ (by omega), atEnd]
    · simp [InkLcm.readout, place, erasedPlace, east, guard, bind, Option.bind] <;> rfl

private theorem fraction_compare_readout_erased (out : Board limits) :
    InkFractionCompare.readout (eraseHeader (0,0) out) = InkFractionCompare.readout out := by
  by_cases east : 0 < out.pos.1
  · have terminal := erased_read out 0 out.pos.2 (east_header _ _ (by omega))
    have order := erased_read out out.pos.1 (out.pos.2-2) (east_header _ _ (by omega))
    have cursor : (eraseHeader (0,0) out).pos = out.pos := rfl
    have mark : sample (eraseHeader (0,0) out) InkFractionOrder.currentOrder =
        sample out InkFractionOrder.currentOrder := by
      simpa [sample, shift, InkDecimal.read, InkFractionOrder.currentOrder, Int.sub_eq_add_neg, cursor] using order
    simp [InkFractionCompare.readout, cursor, terminal, mark]
  · simp [InkFractionCompare.readout, east, guard, bind, Option.bind, eraseHeader] <;> rfl

theorem fraction_comparison_printed_correct (input : Joint.Input .compareFraction) :
    ∃ out actions, Runs (Joint.program .compareFraction) (printedBody .compareFraction (Joint.display .compareFraction input))
      (out,true) actions ∧ (Suite.tasks .compareFraction).decoded.accepts input
        (Joint.readout .compareFraction (eraseHeader (worksheetCursor .compareFraction) out)) := by
  obtain ⟨out, actions, answer, ran, read, correct⟩ := fraction_comparison_with_header input
  exact ⟨out, actions, ran, answer, (fraction_compare_readout_erased out).trans read, correct⟩

theorem lcm_printed_correct (input : Joint.Input .lcm) :
    ∃ out actions, Runs (Joint.program .lcm) (printedBody .lcm (Joint.display .lcm input))
      (out,true) actions ∧ (Suite.tasks .lcm).decoded.accepts input
        (Joint.readout .lcm (eraseHeader (worksheetCursor .lcm) out)) := by
  obtain ⟨out, actions, answer, ran, read, correct⟩ := lcm_with_header input
  exact ⟨out, actions, ran, answer, (lcm_readout_erased out).trans read, correct⟩

theorem gcd_printed_correct (input : Joint.Input .gcd) :
    ∃ out actions, Runs (Joint.program .gcd) (printedBody .gcd (Joint.display .gcd input))
      (out,true) actions ∧ (Suite.tasks .gcd).decoded.accepts input
        (Joint.readout .gcd (eraseHeader (worksheetCursor .gcd) out)) := by
  obtain ⟨out, actions, answer, ran, read, correct⟩ := gcd_with_header input
  exact ⟨out, actions, ran, answer, (gcd_readout_erased out).trans read, correct⟩

theorem factors_printed_correct (input : Joint.Input .factors) :
    ∃ out actions, Runs (Joint.program .factors) (printedBody .factors (Joint.display .factors input))
      (out,true) actions ∧ (Suite.tasks .factors).decoded.accepts input
        (Joint.readout .factors (eraseHeader (worksheetCursor .factors) out)) := by
  obtain ⟨out, actions, answer, ran, read, correct⟩ := factors_with_header input
  exact ⟨out, actions, ran, answer, (factors_readout_erased out).trans read, correct⟩

theorem prime_printed_correct (input : Joint.Input .isPrime) :
    ∃ out actions, Runs (Joint.program .isPrime) (printedBody .isPrime (Joint.display .isPrime input))
      (out,true) actions ∧ (Suite.tasks .isPrime).decoded.accepts input
        (Joint.readout .isPrime (eraseHeader (worksheetCursor .isPrime) out)) := by
  obtain ⟨out, actions, answer, ran, read, correct⟩ := prime_with_header input
  exact ⟨out, actions, ran, answer, (prime_readout_erased out).trans read, correct⟩

theorem decimal_comparison_printed_correct (input : Joint.Input .compareDecimal) :
    ∃ out actions, Runs (Joint.program .compareDecimal)
      (printedBody .compareDecimal (Joint.display .compareDecimal input)) (out,true) actions ∧
      (Suite.tasks .compareDecimal).decoded.accepts input
        (Joint.readout .compareDecimal (eraseHeader (worksheetCursor .compareDecimal) out)) := by
  let old := Joint.display .compareDecimal input
  let original := printedBody .compareDecimal old
  have agrees (p : Site) (inside : InkCompareDecimal.workspace p) : original.ink p = old.ink p := by
    obtain ⟨u,v⟩ := p
    have safe : worksheetCells old.pos (u,v) := by
      change worksheetCells (0,-2) (u,v)
      unfold worksheetCells
      have geometric {x : Int} (hx : x < 0) (hy : 0 < (-2 : Int) + 5) :
          (u,v) ≠ (x, -2+5) := by
        intro eq
        have xu := congrArg Prod.fst eq
        have yv := congrArg Prod.snd eq
        simp only at xu yv
        rcases inside with east | low
        · omega
        · omega
      exact ⟨geometric (by decide) (by decide), geometric (by decide) (by decide)⟩
    exact printed_read .compareDecimal old u v safe
  obtain ⟨out, actions, answer, ran, read, correct⟩ :=
    InkCompareDecimal.solves_compareDecimal_on_worksheet input original rfl agrees
  have sameSite : worksheetCells (worksheetCursor .compareDecimal) (0,-3) := by decide
  have erased (b : Board limits) :
      InkCompareDecimal.readout (eraseHeader (worksheetCursor .compareDecimal) b) =
        InkCompareDecimal.readout b := by
    simp [InkCompareDecimal.readout, InkCompare.readout, InkDecimal.read, eraseHeader, sameSite]
  exact ⟨out, actions, ran, answer, (erased out).trans read, correct⟩

end Grade4.Standing
