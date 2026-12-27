import InkStraightReuse
import InkMultiplyColumn

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Grade4.InkProductReuse
open Ink Ink.Procedure Ink.Preparation SkillModel
open Grade4.InkMultiply Grade4.InkDecimal
private abbrev low := productLowFacts
private abbrev high := productHighFacts
private abbrev target := writeProduct .adjacent

/-- The two operands in the adjacent multiplication layout with a blank workspace. -/
def displayOperands (first second : Digit) : Board limits :=
  ⟨fun point => if point = multiplicandPort.val then some (digitGlyph first) else
    if point = multiplierPort.val then some (digitGlyph second) else none, (0, 0)⟩

private def restrict (table : Table limits) (cue : List (Glyph limits)) : Table limits :=
  {table with
    rows := table.rows.filter (fun row => row.2 == cue)
    bounded := Nat.le_trans (List.length_filter_le ..) table.bounded
    proper := ⟨table.proper.1.filter _, fun row member => table.proper.2 row (List.mem_filter.mp member).1⟩}

private abbrev sevenFiveCue : List (Glyph limits) := [digitGlyph 7, digitGlyph 5]
/-- The existing units and tens tables limited to the cue for 7 × 5. -/
def sevenFive : Code limits :=
  .inferAt (restrict low sevenFiveCue) (.inferAt (restrict high sevenFiveCue) .stop)
private abbrev mastered (code : Code limits) : Prop := code = sevenFive

private abbrev outside := displayOperands 0 0

private def put (board : Board limits) (port : Offset limits) (glyph : Glyph limits) : Board limits :=
  {board with ink := fun site => if site = shift board.pos port.val then some glyph else board.ink site}

private abbrev afterLow := put outside low.target (digitGlyph 0)
private abbrev afterHigh := put afterLow high.target (digitGlyph 0)

private theorem unavailable (board : Board limits)
    (noFill : (fill (restrict low sevenFiveCue) board).isNone = true) :
    ∀ source, mastered source → ¬ Completed source board := by
  rintro source rfl ⟨output, actions, fuel, trace, ran⟩
  have missing := Option.isNone_iff_eq_none.mp noFill
  cases fuel <;> simp [sevenFive, evaluate, missing] at ran

/-- Both procedures commit on 7 × 5 with the same two writes and final board. -/
theorem sevenFive_runs :
    ∃ output : Board limits,
      let actions : List (Action limits) :=
        [.lookup (offset 1 (-4)) [multiplicandPort, multiplierPort] (some (digitGlyph 5)),
          .lookup (offset 1 (-3)) [multiplicandPort, multiplierPort] (some (digitGlyph 3))]
      Runs sevenFive (displayOperands 7 5) (output, true) actions ∧
      Runs (writeProduct .adjacent) (displayOperands 7 5) (output, true) actions := by
  refine ⟨put (put (displayOperands 7 5) low.target (digitGlyph 5)) high.target (digitGlyph 3), ?_, ?_⟩
  · exact ⟨3, [lookup (restrict low sevenFiveCue), lookup (restrict high sevenFiveCue)], rfl⟩
  · exact ⟨3, [lookup low, lookup high], rfl⟩

private theorem zeroProduct_is_cold : ColdRun mastered target outside := by
  exact .lookup (unavailable outside (by decide +kernel))
    (updated := afterLow) rfl
    (.lookup (unavailable afterLow (by decide +kernel))
      (updated := afterHigh) rfl
      (.stop (unavailable afterHigh (by decide +kernel))))

/-- Mastering the two-digit product for 7 and 5 does not change any attainable charge
pair for the full adjacent two-digit product procedure. -/
theorem adjacent_charges {prices : Weights} {work peak : Nat} :
    Achievable prices (· = sevenFive) (writeProduct .adjacent) work peak ↔
      Achievable prices (fun _ => False) (writeProduct .adjacent) work peak :=
  unchanged_achievable_of_cold_run zeroProduct_is_cold

end Grade4.InkProductReuse
