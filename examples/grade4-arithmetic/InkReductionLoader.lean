import InkGcdHandoff
import InkDivideFrame

/-! Loading fraction operands from aligned little-endian digit rows. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (Band BandSlots LeftTrack)
open InkGcd (handoff)

private abbrev locateRightEdge : Code limits := .sweep hasColumn (.move east .stop) .stop

/-- Load the numerator below the cursor into the unread dividend track. Load the
denominator under the cursor into the divisor track and seed partial remainder zero. -/
def load : Code limits := append locateRightEdge handoff

/-- Two aligned operand rows followed by blank work space. The upper row is the
denominator and the row two places below it is the numerator. -/
structure Operands (input : Board limits) (y : Int) (columns : Columns) : Prop where
  cursor : input.pos = (0,y)
  numerator : InkGcd.DigitRow input 0 (y-2) (columns.map Prod.fst)
  denominator : InkGcd.DigitRow input 0 y (columns.map Prod.snd)
  blank : ∀ u v, v ≤ y+4 → v ≠ y → v ≠ y-2 → input.ink (u,v) = none

private theorem asBand (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) :
    Band input y (columns.map Prod.swap) [] [] false := by
  refine ⟨ready.cursor, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [InkDecimal.read, List.getElem?_map, Option.map_map, Int.sub_zero, Function.comp_def] using
      ready.denominator.cell i
  · intro i
    simpa [InkDecimal.read, List.getElem?_map, Option.map_map, Int.sub_zero, Function.comp_def] using
      ready.numerator.cell i
  · intro i
    exact ready.denominator.before _ (by omega)
  · intro i
    exact ready.blank _ _ (by omega) (by omega) (by omega)
  · exact ready.denominator.before _ (by omega)
  · intro u v below outside
    change input.ink (u,v) = none
    simp only [BandSlots, List.length_map] at outside
    by_cases upper : v = y
    · subst v
      exact ready.denominator.after _ (by simp; omega)
    · by_cases lower : v = y-2
      · subst v
        by_cases neg : u < 0
        · exact ready.numerator.before _ neg
        · exact ready.numerator.after _ (by simp; omega)
      · exact ready.blank _ _ below upper lower

/-- The loader works for arbitrary width and does no arithmetic on the operands.
The next live band has the unchanged numerator and denominator and a zero remainder. -/
theorem load_frame_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) :
    ∃ output actions level, Runs load input (output,true) actions ∧ level+6 < y ∧
      Band output level (columns.map (fun pair => (0,pair.2))) (columns.map Prod.fst).reverse [] false ∧
      (0 < columns.length → InkGcd.Covered output ((columns.length : Int)-1) level y) ∧ InkGcd.TransferFrame input output columns.length y := by
  have loaded := asBand input y columns ready
  obtain ⟨edge, front, scanned, pos, ink⟩ := loaded.scanRight_runs
  obtain ⟨output, tail, level, routed, lower, band, guide, frame⟩ :=
    InkGcd.handoff_frame_runs input edge y (columns.map Prod.swap) [] loaded pos ink
  obtain ⟨actions, ran⟩ := runs_then ⟨front, scanned⟩ ⟨tail, routed⟩
  refine ⟨output, actions, level, ran, lower,
    by simpa [List.map_map, Function.comp_def, Prod.swap] using band, by simpa using guide, ?_⟩
  intro u v safe
  rw [frame u v (by simpa using safe),ink]

theorem load_covered_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) :
    ∃ output actions level, Runs load input (output,true) actions ∧ level < y ∧
      Band output level (columns.map (fun pair => (0,pair.2))) (columns.map Prod.fst).reverse [] false ∧
      (0 < columns.length → InkGcd.Covered output ((columns.length : Int)-1) level y) := by
  obtain ⟨out,actions,level,ran,below,band,guide,_⟩ := load_frame_runs input y columns ready
  exact ⟨out,actions,level,ran,by omega,band,guide⟩

theorem load_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) :
    ∃ output actions level, Runs load input (output,true) actions ∧ level < y ∧
      Band output level (columns.map (fun pair => (0,pair.2))) (columns.map Prod.fst).reverse [] false := by
  obtain ⟨output, actions, level, ran, lower, band, _⟩ := load_covered_runs input y columns ready
  exact ⟨output, actions, level, ran, lower, band⟩

/-- Display an unreduced fraction with a spare high place for division. -/
def fractionDisplay (input : FractionForm) : Board limits :=
  let columns := decimalColumns input.num input.den ++ [(0,0)]
  ⟨fun (x,y) =>
    if 0 ≤ x then
      if y = -2 then columns[x.toNat]?.map (digitGlyph ∘ Prod.fst)
      else if y = 0 then columns[x.toNat]?.map (digitGlyph ∘ Prod.snd)
      else none
    else none, (0,0)⟩

theorem fractionDisplay_operands (input : FractionForm) :
    Operands (fractionDisplay input) 0 (decimalColumns input.num input.den ++ [(0,0)]) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x
    by_cases h : 0 ≤ x <;>
      simp only [fractionDisplay, Int.zero_sub, h, ite_true, ite_false, List.getElem?_map,
        Option.map_map, Int.sub_zero]
  · intro x
    by_cases h : 0 ≤ x <;>
      simp only [fractionDisplay, h, ite_true, ite_false, List.getElem?_map, Option.map_map, Int.sub_zero,
        show ¬ (0 : Int) = -2 by decide]
  · intro x y _ high low
    simp [fractionDisplay, high, show y ≠ -2 by omega]

end Grade4.InkReduction
