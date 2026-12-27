import InkStandingJoint

/-! Fraction reduction and decimal conversion with a printed operation sign. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel Contracts InkDecimal Ink.Procedure Ink.Preparation InkBand

private theorem right_of_sign (base x y : Int) (east : -1 ≤ x) :
    worksheetCells (0,base) (x,y) := by
  constructor <;> intro equal <;> have column := congrArg Prod.fst equal
  · change x = -6 at column
    omega
  · change x = -5 at column
    omega

private theorem read_erased (base : Int) (board : Board limits) (x y : Int) (east : -1 ≤ x) :
    read (eraseHeader (0,base) board) x y = read board x y := by
  simp [InkDecimal.read, eraseHeader, right_of_sign base x y east]

private theorem parse_erased (base : Int) (board : Board limits) (x y : Int) (u v fuel : Nat)
    (bounded : (fuel : Int) ≤ x+2) :
    InkReduction.parseRows (eraseHeader (0,base) board) x y u v fuel =
      InkReduction.parseRows board x y u v fuel := by
  induction fuel generalizing x u v with
  | zero => rfl
  | succ fuel ih =>
    have east : -1 ≤ x := by omega
    simp only [InkReduction.parseRows, read_erased base board x y east, read_erased base board x (y+1) east]
    split <;> try rfl
    split
    · exact ih _ _ _ (by omega)
    · rfl

private theorem readout_erased (base : Int) (board : Board limits) :
    InkReduction.readReduced (eraseHeader (0,base) board) = InkReduction.readReduced board := by
  cases atCursor : board.pos with
  | mk x y =>
    have erasedCursor : (eraseHeader (0,base) board).pos = (x,y) := atCursor
    by_cases positive : 0 < x
    · have east : -1 ≤ x := by omega
      have bounded : ((x.toNat+1 : Nat) : Int) ≤ (x-1)+2 := by omega
      simp only [InkReduction.readReduced, erasedCursor, atCursor, read_erased base board x y east,
        read_erased base board x (y+1) east, parse_erased base board (x-1) y 0 0 _ bounded]
    · simp only [InkReduction.readReduced, erasedCursor, atCursor, positive, false_and, guard, ite_false] <;> rfl

private theorem signs_outside_rows (tag : Tag) (board : Board limits) (cursor : board.pos = (0,0))
    (x y : Int) (inside : y ≤ 4 ∨ y = 6 ∨ 0 ≤ x) :
    (printedBody tag board).ink (x,y) = board.ink (x,y) := by
  have first : (x,y) ≠ firstSite board.pos := by
    rw [cursor]
    change (x,y) ≠ (-6,5)
    simp only [ne_eq, Prod.mk.injEq]
    omega
  have second : (x,y) ≠ secondSite board.pos := by
    rw [cursor]
    change (x,y) ≠ (-5,5)
    simp only [ne_eq, Prod.mk.injEq]
    omega
  simp [printedBody, first, second]

theorem serves_reduce_fraction (prices : Weights) (law : Overlap.Law)
    (board : (representations .reduceFraction).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .reduceFraction).concreteTask.accepts board
        ((representations .reduceFraction).abstractOutput output)) := by
  apply serves_printed .reduceFraction prices law _ board
  intro input
  let old := InkReduction.fractionDisplay input
  let body := printedBody .reduceFraction old
  let columns := decimalColumns input.num input.den
  have agree (x y : Int) (inside : y ≤ 4 ∨ y = 6 ∨ 0 ≤ x) : body.ink (x,y) = old.ink (x,y) :=
    signs_outside_rows .reduceFraction old rfl x y inside
  have original := InkReduction.fractionDisplay_operands input
  have ready : InkReduction.Operands body 0 (columns ++ [(0,0)]) := by
    refine ⟨rfl, original.numerator.congr (fun _ => agree _ _ (.inl (by decide))),
      original.denominator.congr (fun _ => agree _ _ (.inl (by decide))), ?_⟩
    intro x y below high low
    rw [agree x y (.inl below)]
    exact original.blank x y below high low
  have ⟨num, den⟩ := decimalColumns_values input.num input.den
  obtain ⟨output, actions, answer, ran, readback, correct⟩ :=
    InkReduction.reduce_padded_runs body columns ready (den.symm ▸ input.den_pos)
      (fun x y east above _ => by
        rw [agree x y (.inr (.inr east))]
        simp [old, InkReduction.fractionDisplay, show y ≠ -2 by omega, show y ≠ 0 by omega])
  refine ⟨output, actions, ran, answer, ?_, ?_⟩
  · change InkReduction.readReduced (eraseHeader (0,0) output) = some answer
    rwa [readout_erased 0]
  · change reduceFractionCorrect input answer
    simpa [reduceFractionCorrect, columns, num, den] using correct

theorem serves_decimal_to_fraction (prices : Weights) (law : Overlap.Law)
    (board : (representations .decimalToFraction).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .decimalToFraction).concreteTask.accepts board
        ((representations .decimalToFraction).abstractOutput output)) := by
  apply serves_printed .decimalToFraction prices law _ board
  intro input
  let old := InkReduction.decimalDisplay input
  obtain ⟨output, actions, answer, ran, readback, correct⟩ :=
    InkReduction.decimal_to_fraction_on_worksheet input (printedBody .decimalToFraction old) rfl
      (signs_outside_rows .decimalToFraction old rfl)
  refine ⟨output, actions, ran, answer, ?_, correct⟩
  change InkReduction.readReduced (eraseHeader (0,0) output) = some answer
  rwa [readout_erased 0]

private theorem sign_outside_routing (tag : Tag) (old : Board limits)
    (cursor : old.pos = (0, InkFractionArithmetic.origin)) (x y : Int)
    (inside : InkFractionArithmetic.routingCells x y) :
    read (printedBody tag old) x y = read old x y := by
  have first : (x,y) ≠ firstSite old.pos := by
    intro equal
    rw [cursor] at equal
    change (x,y) = (-6,35) at equal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    exact (by unfold InkFractionArithmetic.routingCells; decide : ¬ InkFractionArithmetic.routingCells (-6) 35) inside
  have second : (x,y) ≠ secondSite old.pos := by
    intro equal
    rw [cursor] at equal
    change (x,y) = (-5,35) at equal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    exact (by unfold InkFractionArithmetic.routingCells; decide : ¬ InkFractionArithmetic.routingCells (-5) 35) inside
  simp [InkDecimal.read, printedBody, first, second]

theorem serves_add_fraction (prices : Weights) (law : Overlap.Law)
    (board : (representations .addFraction).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .addFraction).concreteTask.accepts board
        ((representations .addFraction).abstractOutput output)) := by
  apply serves_printed .addFraction prices law _ board
  intro input
  let old := InkFractionArithmetic.display input
  let body := printedBody .addFraction old
  obtain ⟨loaded, pre, front, rows, clear⟩ := InkFractionArithmetic.fraction_operands_on_worksheet
    input .add body rfl (sign_outside_routing .addFraction old rfl) (by intro h; contradiction)
  obtain ⟨output, post, answer, back, decoded, correct⟩ := Joint.reducer loaded _ _ rows clear
  obtain ⟨actions, ran⟩ := runs_then ⟨pre,front⟩ ⟨post,back⟩
  refine ⟨output, actions, ran, answer, ?_, correct⟩
  change InkReduction.readReduced (eraseHeader (0, InkFractionArithmetic.origin) output) = some answer
  rw [readout_erased]
  exact decoded

theorem serves_subtract_fraction (prices : Weights) (law : Overlap.Law)
    (board : (representations .subtractFraction).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .subtractFraction).concreteTask.accepts board
        ((representations .subtractFraction).abstractOutput output)) := by
  apply serves_printed .subtractFraction prices law _ board
  intro input
  let old := InkFractionArithmetic.display input.val
  let body := printedBody .subtractFraction old
  obtain ⟨loaded, pre, front, rows, clear⟩ := InkFractionArithmetic.fraction_operands_on_worksheet
    input.val .subtract body rfl (sign_outside_routing .subtractFraction old rfl) (fun _ => input.property)
  obtain ⟨output, post, answer, back, decoded, correct⟩ := Joint.reducer loaded _ _ rows clear
  obtain ⟨actions, ran⟩ := runs_then ⟨pre,front⟩ ⟨post,back⟩
  refine ⟨output, actions, ran, answer, ?_, correct⟩
  change InkReduction.readReduced (eraseHeader (0, InkFractionArithmetic.origin) output) = some answer
  rw [readout_erased]
  exact decoded

theorem serves_multiply_fraction_whole (prices : Weights) (law : Overlap.Law)
    (board : (representations .multiplyFractionWhole).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .multiplyFractionWhole).concreteTask.accepts board
        ((representations .multiplyFractionWhole).abstractOutput output)) := by
  apply serves_printed .multiplyFractionWhole prices law _ board
  intro input
  let old := InkFractionArithmetic.wholeDisplay input
  let body := printedBody .multiplyFractionWhole old
  obtain ⟨loaded, pre, front, rows, clear⟩ := InkFractionArithmetic.whole_operands_on_worksheet
    input body rfl (sign_outside_routing .multiplyFractionWhole old rfl)
  obtain ⟨output, post, answer, back, decoded, correct⟩ := Joint.reducer loaded _ _ rows clear
  obtain ⟨actions, ran⟩ := runs_then ⟨pre,front⟩ ⟨post,back⟩
  refine ⟨output, actions, ran, answer, ?_, correct⟩
  change InkReduction.readReduced (eraseHeader (0, InkFractionArithmetic.origin) output) = some answer
  rw [readout_erased]
  exact decoded

end Grade4.Standing
