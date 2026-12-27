import InkMultiplyLayout

/-! Arbitrary-width multiplication by successive shifted decimal partial products. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Grade4.InkMultiply
open Ink Ink.Procedure InkDecimal InkBand
local notation "cell" => InkDecimal.read

private theorem distinct_bands {j k w : Nat} {u v : Int} (earlier : j < k)
    (old : Writes 0 (height j) w u v) (new : Writes 0 (height k) w u v) : False := by
  obtain ⟨i, _, old⟩ := old
  obtain ⟨l, _, new⟩ := new
  dsimp [height, columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at old new
  omega

private theorem display_fresh (a b initial w m k : Nat) (u v : Int)
    (written : Writes 0 (height k) w u v) :
    cell (displayOperands a b initial w m) u v = none := by
  obtain ⟨i, _, place⟩ := written
  dsimp [columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY, height] at place
  dsimp only [displayOperands, InkDecimal.read]
  unfold height
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by intro h; omega),
    ite_eq_right (by intro h; omega), ite_eq_right (by intro h; omega)]

private theorem margin_safe (j w : Nat) (v : Int) (other : v ≠ height j+4 ∧ v ≠ height j-1 ∧ v ≠ height j+1) :
    ¬ Writes 0 (height j) w 0 v := by
  rintro ⟨i, _, place⟩
  dsimp [columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at place
  omega

private theorem negative_safe (j w : Nat) (u v : Int) (negative : u < 0) :
    ¬ Writes 0 (height j) w u v := by
  rintro ⟨i, _, place⟩
  dsimp [columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at place
  omega

private theorem header_ink (a b initial w m j : Nat) :
    cell (displayOperands a b initial w m) 0 (height j) =
      if j < m then some (digitGlyph (digitAt b j)) else none := by
  have atDigit : (height j / 7).toNat = j := by simp [height]
  by_cases inside : j < m
  · simp only [displayOperands, InkDecimal.read]
    rw [ite_eq_right (by unfold height; omega), ite_eq_right (by unfold height; omega),
      ite_eq_right (by unfold height; omega), ite_eq_right (by unfold height; omega),
      ite_eq_left ⟨by trivial, by unfold height; omega, by unfold height; omega, by simp [height]⟩, ite_eq_left inside, atDigit]
  · simp only [displayOperands, InkDecimal.read]
    rw [ite_eq_right (by unfold height; omega), ite_eq_right (by unfold height; omega),
      ite_eq_right (by unfold height; omega), ite_eq_right (by unfold height; omega),
      ite_eq_right (by unfold height; omega), ite_eq_right inside]

private theorem carry_ink (a b initial w m j : Nat) (inside : j < m) :
    cell (displayOperands a b initial w m) 0 (height j - 2) = some (digitGlyph 0) := by
  simp only [displayOperands, InkDecimal.read]
  rw [ite_eq_right (by unfold height; omega), ite_eq_right (by unfold height; omega),
    ite_eq_right (by unfold height; omega), ite_eq_left ⟨by trivial, by unfold height; omega, by unfold height; omega, by simp [height]⟩]

private theorem shift_zero_ink (a b initial w m j : Nat) (positive : 0 < j) (inside : j ≤ m) :
    cell (displayOperands a b initial w m) 0 (height j - 4) = some (digitGlyph 0) := by
  simp only [displayOperands, InkDecimal.read]
  rw [ite_eq_right (by unfold height; omega), ite_eq_right (by unfold height; omega),
    ite_eq_left ⟨by trivial, by unfold height; omega, by unfold height; omega, by simp [height]⟩]

private theorem acc_after_blank (a b initial w m j i : Nat) (inside : w ≤ i) :
    cell (displayOperands a b initial w m) (columnX 0 i) (height j + 4) = none := by
  simp [displayOperands, InkDecimal.read, height, columnX, Int.add_emod, Nat.not_lt.mpr inside]

private structure Ready (original board : Board limits) (w k a acc : Nat) : Prop where
  cursor : board.pos = (0,height k)
  source : ∀ i : Nat, i < w → cell board (columnX 0 i) (height k-4) =
    some (digitGlyph (digitAt a i))
  accumulator : Accumulator board (height k) w acc
  untouched : ∀ u v, (∀ j < k, ¬ Writes 0 (height j) w u v) →
    cell board u v = cell original u v

private theorem initial_ready (a b initial w m : Nat) :
    Ready (displayOperands a b initial w m) (displayOperands a b initial w m) w 0 a initial := by
  refine ⟨rfl, ?_, ⟨rfl, ?_⟩, fun _ _ _ => rfl⟩
  · intro i inside
    have atDigit : (columnX 0 i / 2).toNat = i := by dsimp [columnX]; omega
    have printed : columnX 0 i % 2 = 0 ∧ 0 ≤ columnX 0 i ∧ columnX 0 i < 2*(w : Int) := by
      dsimp [columnX]; omega
    simp only [displayOperands, InkDecimal.read, height, Int.natCast_zero, Int.mul_zero, Int.zero_sub]
    rw [ite_eq_left ⟨by trivial, printed.2.1, printed.1, printed.2.2⟩, atDigit]
  · intro i
    have atDigit : (columnX 0 i / 2).toNat = i := by dsimp [columnX]; omega
    by_cases inside : i < w
    · have printed : columnX 0 i % 2 = 0 ∧ 0 ≤ columnX 0 i ∧ columnX 0 i < 2*(w : Int) := by
        dsimp [columnX]; omega
      simp only [displayOperands, InkDecimal.read, height, Int.natCast_zero, Int.mul_zero, Int.zero_sub]
      rw [ite_eq_right (by omega), ite_eq_left ⟨by trivial, printed.2.1, printed.1, printed.2.2⟩, ite_eq_left inside, atDigit]
    · have unprinted : ¬ columnX 0 i < 2*(w : Int) := by dsimp [columnX]; omega
      simp only [displayOperands, InkDecimal.read, height, Int.natCast_zero, Int.mul_zero, Int.zero_sub]
      simp [inside, columnX] <;> omega

/-- An independent panel can share a sheet with other marks above and below its workspace. -/
def OnWorksheet (board expected : Board limits) (m : Nat) : Prop :=
  ∀ x y : Int, -2 ≤ x → -4 ≤ y → y ≤ height m → cell board x y = cell expected x y

private theorem initial_on_sheet (a b initial w m : Nat) (board : Board limits)
    (cursor : board.pos = (0,0))
    (sheet : OnWorksheet board (displayOperands a b initial w m) m) :
    Ready board board w 0 a initial := by
  have template := initial_ready a b initial w m
  refine ⟨cursor, ?_, ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro i inside
    rw [sheet _ _ (by (try dsimp [columnX]); omega) (by decide) (by unfold height; omega)]
    exact template.source i inside
  · rw [sheet _ _ (by (try dsimp [columnX]); omega) (by decide) (by unfold height; omega)]
    exact template.accumulator.left
  · intro i
    rw [sheet _ _ (by (try dsimp [columnX]); omega) (by decide) (by unfold height; omega)]
    exact template.accumulator.row i

private theorem update_runs (left right initial w m k a acc : Nat) (original board : Board limits)
    (sheet : OnWorksheet original (displayOperands left right initial w m) m)
    (before : Ready original board w k a acc) (inside : k < m) :
    sees board headSensor = true ∧
    ∃ out actions, Runs partialProduct board (out,true) actions ∧
      Ready original out w (k+1) (10*a)
        (a*(digitAt right k).val+acc) := by
  let b := digitAt right k
  have margin (v : Int) (safe : ∀ j < k, v ≠ height j+4 ∧ v ≠ height j-1 ∧ v ≠ height j+1) :
      cell board 0 v = cell original 0 v :=
    before.untouched 0 v fun j earlier => margin_safe j w v (safe j earlier)
  have header : cell board 0 (height k) = some (digitGlyph b) := by
    rw [margin _ (by intro j earlier; unfold height; omega),
      sheet _ _ (by (try dsimp [columnX]); omega) (by unfold height; omega) (by unfold height; omega)]
    simpa [inside, b] using header_ink left right initial w m k
  have incoming : cell board 0 (height k-2) = some (digitGlyph 0) := by
    rw [margin _ (by intro j earlier; unfold height; omega),
      sheet _ _ (by (try dsimp [columnX]); omega) (by unfold height; omega) (by unfold height; omega)]
    exact carry_ink left right initial w m k inside
  have ready : BandReady board 0 (height k) w a acc b 0 := by
    refine ⟨before.cursor, before.source, (fun i _ => before.accumulator.row i), header, incoming, ?_⟩
    intro u v written
    rw [before.untouched u v (fun j earlier old => distinct_bands earlier old written)]
    have inStrip : -4 ≤ v ∧ v ≤ height m := by
      obtain ⟨i, _, place⟩ := written
      dsimp [height, ColumnSpacing.relayY, columnXFor, ColumnSpacing.stride] at *
      omega
    have east : -2 ≤ u := by
      obtain ⟨i, _, place⟩ := written
      dsimp [columnXFor, ColumnSpacing.stride] at place
      omega
    rw [sheet _ _ east inStrip.1 inStrip.2]
    exact display_fresh left right initial w m k u v written
  obtain ⟨marked, front, ran, atEnd, result, shifted, frame⟩ :=
    band_runs w board 0 (height k) a acc b 0 ready
  have accumulatorStill : Accumulator marked (height k) w acc := by
    refine ⟨?_, ?_⟩
    · rw [frame _ _ (negative_safe _ _ _ _ (by decide))]
      exact before.accumulator.left
    · intro i
      rw [frame _ _ ?_]
      · exact before.accumulator.row i
      · rintro ⟨j, _, place⟩
        dsimp [columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at *
        omega
  obtain ⟨out, tail, moved, same, atOut⟩ :=
    nextBand_runs marked (height k) w acc atEnd accumulatorStill
  obtain ⟨acts, finished⟩ := runs_then ⟨front, ran⟩ ⟨tail, moved⟩
  have seen : sees board headSensor = true := by
    have digit : sample board multiplierPort = some (digitGlyph b) := by
      simpa [sample, shift, before.cursor, InkDecimal.read] using header
    simp [sees, digit]
  have unchanged (u v : Int) : cell out u v = cell marked u v := by
    simp [InkDecimal.read, same]
  have heightNext : height (k+1) = height k+7 := by unfold height; omega
  have sourceY : height (k+1) - 4 = height k + 3 := by omega
  have accY : height (k+1) - 3 = height k + 4 := by omega
  have earlier (v : Int) (above : height k+3 ≤ v) (u : Int) (j : Nat) (prior : j < k) :
      ¬ Writes 0 (height j) w u v := by
    rintro ⟨i, _, place⟩
    dsimp [height, ColumnSpacing.relayY, columnXFor, ColumnSpacing.stride] at *
    omega
  refine ⟨seen, out, acts, finished, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simpa [heightNext] using atOut
  · intro i bound
    rw [unchanged, sourceY]
    cases i with
    | zero =>
      have atZero : columnX 0 0 = 0 := rfl
      rw [atZero, frame _ _ (margin_safe _ _ _ (by omega)), ← sourceY]
      rw [margin _ (by intro j prior; unfold height; omega),
        sheet _ _ (by (try dsimp [columnX]); omega) (by unfold height; omega) (by unfold height; omega)]
      have zero : digitAt (10*a) 0 = 0 := by apply Fin.ext; simp [digitAt, units]
      rw [zero]
      exact shift_zero_ink left right initial w m (k+1) (by omega) (by omega)
    | succ i =>
      rw [shifted i (by omega), digitAt_succ]
      simp
  · rw [unchanged, frame _ _ (negative_safe _ _ _ _ (by decide)),
      before.untouched _ _ (fun j _ => negative_safe j w _ _ (by decide)),
      sheet _ _ (by (try dsimp [columnX]); omega) (by unfold height; omega) (by unfold height; omega)]
    simp [displayOperands, InkDecimal.read, height]
  · intro i
    rw [unchanged, accY]
    by_cases inRow : i < w
    · simpa [inRow] using result i inRow
    · rw [ite_eq_right inRow, frame _ _ ?_,
        before.untouched _ _ (earlier _ (by omega) _),
        sheet _ _ (by (try dsimp [columnX]); omega) (by unfold height; omega) (by unfold height; omega)]
      · exact acc_after_blank left right initial w m k i (by omega)
      · rintro ⟨j, _, place⟩
        dsimp [columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at *
        omega
  · intro u v safe
    rw [unchanged, frame _ _ (safe k (by omega)), before.untouched _ _ (fun j prior => safe j (by omega))]

theorem arithmetic_step (a acc b k : Nat) :
    (a*(digitAt b k).val+acc) + (10*a) * (b / 10^(k+1)) =
      acc + a * (b / 10^k) := by
  have tail : b / 10^(k+1) = (b / 10^k) / 10 := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [tail]
  change (a*((b/10^k)%10)+acc) + (10*a) * ((b / 10^k)/10) = _
  rw [show (10*a) * ((b / 10^k)/10) = a * (10 * ((b / 10^k)/10)) by
    ac_rfl]
  rw [Nat.add_comm (a*((b/10^k)%10)) acc, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]

/-- Run a populated multiplication panel while retaining the other regions of the sheet. -/
theorem solves_on_worksheet (left right initial w m : Nat) (original : Board limits)
    (cursor : original.pos = (0,0))
    (sheet : OnWorksheet original (displayOperands left right initial w m) m)
    (rightWidth : 0 < m) (rightSmall : right < 10^m)
    (leftWidth : 0 < w) (productSmall : left * right + initial < 10^w) :
    ∃ out actions, Runs program original (out,true) actions ∧
      readout out = some (left*right+initial) ∧ out.pos = (columnX 0 w,height m) ∧
      Accumulator out (height m) w (left*right+initial) ∧
      (∀ j : Nat, j ≤ m → cell out 0 (height j) =
        if j < m then some (digitGlyph (digitAt right j)) else none) ∧
      (∀ u v : Int, u < 0 ∨ v < -4 ∨ height m < v → cell out u v = cell original u v) ∧
      (∀ u v : Int, (∀ j < m, ¬ Writes 0 (height j) w u v) →
        cell out u v = cell original u v) := by
  let inv (k : Nat) (board : Board limits) :=
    ∃ a acc, Ready original board w k a acc ∧ acc + a * (right / 10^k) = left * right + initial
  have step (k : Nat) (inside : k < m) (board : Board limits) (valid : inv k board) :
      sees board headSensor = true ∧
        ∃ out actions, Runs partialProduct board (out,true) actions ∧ inv (k+1) out := by
    obtain ⟨a, acc, ready, balance⟩ := valid
    obtain ⟨seen, out, acts, ran, next⟩ := update_runs left right initial w m k a acc original board sheet ready inside
    exact ⟨seen, out, acts, ran, _, _, next, (arithmetic_step a acc right k).trans balance⟩
  have halt (board : Board limits) (valid : inv m board) : sees board headSensor = false := by
    obtain ⟨a, acc, ready, _⟩ := valid
    have blank : cell board 0 (height m) = none := by
      rw [ready.untouched _ _ (fun j prior => margin_safe _ _ _ (by unfold height; omega)),
        sheet _ _ (by decide) (by unfold height; omega) (Int.le_refl _)]
      simpa using header_ink left right initial w m m
    have sampleBlank : sample board multiplierPort = none := by
      simpa [sample, shift, ready.cursor, InkDecimal.read] using blank
    simp [sees, sampleBlank]
  have start : inv 0 original :=
    ⟨left, initial, initial_on_sheet left right initial w m original cursor sheet, by simp [Nat.add_comm]⟩
  obtain ⟨finished, front, computed, a, acc, ready, balance⟩ :=
    sweep_runs headSensor partialProduct inv m step halt original start
  obtain ⟨out, tail, scanned, sameInk, atEnd⟩ :=
    scan_runs finished (height m) w acc ready.cursor ready.accumulator
  obtain ⟨actions, executed⟩ := runs_then ⟨front, computed⟩ ⟨tail, scanned⟩
  have row : Accumulator out (height m) w acc :=
    ⟨by simpa [InkDecimal.read, sameInk] using ready.accumulator.left,
      fun i => by simpa [InkDecimal.read, sameInk] using ready.accumulator.row i⟩
  have accValue : acc = left * right + initial := by simpa [Nat.div_eq_of_lt rightSmall] using balance
  have header (j : Nat) (within : j ≤ m) : cell out 0 (height j) =
      if j < m then some (digitGlyph (digitAt right j)) else none := by
    simp only [InkDecimal.read, sameInk]
    change cell finished 0 (height j) = _
    rw [ready.untouched _ _ (fun k _ => margin_safe _ _ _ (by unfold height; omega)),
      sheet _ _ (by (try dsimp [columnX]); omega) (by unfold height; omega) (by unfold height; omega)]
    exact header_ink left right initial w m j
  have terminal : cell out 0 (height m) = none := by simpa using header m (Nat.le_refl _)
  let last := m-1
  have lastHeight : height m - 7 = height last := by dsimp [height, last]; omega
  have previous : cell out 0 (height m-7) = some (digitGlyph (digitAt right last)) := by
    simpa [lastHeight, show last < m by dsimp [last]; omega] using header last (by dsimp [last]; omega)
  refine ⟨out, actions, executed, ?_, atEnd, accValue ▸ row, header, ?_, ?_⟩
  · have value := readout_eq out (height m) w acc atEnd row leftWidth
      (by unfold height; omega) (by simp [height]) terminal (digitAt right last) previous
    simpa [accValue, Nat.mod_eq_of_lt productSmall] using value

  · intro u v outside
    simp only [InkDecimal.read, sameInk]
    apply ready.untouched
    intro j prior
    rintro ⟨i, _, place⟩
    unfold height at outside place
    dsimp [columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at place
    omega
  · intro u v untouched
    simpa only [InkDecimal.read, sameInk] using ready.untouched u v untouched

theorem solves_with_accumulator (left right initial w : Nat)
    (leftWidth : 0 < w) (productSmall : left * right + initial < 10^w) :
    ∃ out actions, Runs program (displayOperands left right initial w (width right)) (out,true) actions ∧
      readout out = some (left*right+initial) ∧ out.pos.2 = height (width right) ∧
      ∀ j : Nat, cell out 0 (height j) =
        if j < width right then some (digitGlyph (digitAt right j)) else none := by
  obtain ⟨out, actions, ran, result, atEnd, _, header, untouched, _⟩ :=
    solves_on_worksheet left right initial w (width right) _ rfl (fun _ _ _ _ _ => rfl)
      (width_pos right) (width_bound right) leftWidth productSmall
  refine ⟨out, actions, ran, result, congrArg Prod.snd atEnd, fun j => ?_⟩
  by_cases within : j ≤ width right
  · exact header j within
  · rw [untouched _ _ (.inr (.inr (by unfold height; omega)))]
    exact header_ink left right initial w (width right) j

theorem solves_multiplication (input : Nat × Nat) :
    ∃ out actions, Runs program (display input) (out,true) actions ∧
      readout out = some (input.1*input.2) := by
  have widthPositive : 0 < width input.1 + width input.2 := by
    have := width_pos input.1
    omega
  have small : input.1 * input.2 + 0 < 10 ^ (width input.1 + width input.2) := by
    rw [Nat.pow_add, Nat.add_zero]
    exact Nat.mul_lt_mul_of_lt_of_lt (width_bound input.1) (width_bound input.2)
  obtain ⟨out, actions, ran, read, _⟩ :=
    solves_with_accumulator input.1 input.2 0 _ widthPositive small
  exact ⟨out, actions, ran, read⟩

/-- Every completed evaluator run on the displayed input commits and returns its product. -/
theorem multiplication_readout (input : Nat × Nat) (fuel : Nat) (out : Board limits)
    (commit : Bool) (trace : SkillModel.Trace (Code limits))
    (ran : eval fuel program (display input) = some ((out,commit),trace)) :
    commit = true ∧ readout out = some (input.1*input.2) := by
  obtain ⟨correct, actions, ⟨needed, account, witness⟩, answer⟩ := solves_multiplication input
  have witness : eval needed program (display input) = some ((correct,true),account) :=
    eval_iff_exists_actions.mpr ⟨actions, witness⟩
  have same := Option.some.inj
    ((eval_stable (Nat.le_max_left fuel needed) ran).symm.trans
      (eval_stable (Nat.le_max_right fuel needed) witness))
  obtain ⟨output, _⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj output
  exact ⟨rfl, answer⟩

theorem solves_multiply_task (input : Nat × Nat) :
    ∃ out actions answer, Runs program (display input) (out,true) actions ∧
      readout out = some answer ∧ multiplyCorrect input answer := by
  obtain ⟨out, actions, ran, read⟩ := solves_multiplication input
  exact ⟨out, actions, _, ran, read, rfl⟩

end Grade4.InkMultiply
