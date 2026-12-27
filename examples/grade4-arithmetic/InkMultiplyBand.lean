import InkMultiplyColumn

/-! One horizontal pass accumulates a shifted decimal partial product. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Grade4.InkMultiply
open Ink Ink.Procedure InkDecimal InkBand
local notation "cell" => InkDecimal.read

def digitAt (value index : Nat) : Digit := units (value / 10 ^ index)

theorem digitAt_succ (value index : Nat) : digitAt value (index+1) = digitAt (value/10) index := by
  unfold digitAt
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem digitAt_zero (value : Nat) : digitAt value 0 = units value := by simp [digitAt]

abbrev columnXFor (spacing : ColumnSpacing) (x : Int) (i : Nat) :=
  x + spacing.stride * (i : Int)

abbrev columnX (x : Int) (i : Nat) := x + 2 * (i : Int)

private theorem stride_min (spacing : ColumnSpacing) : 2 ≤ spacing.stride := by cases spacing <;> decide
private theorem relay_range (spacing : ColumnSpacing) : 0 ≤ spacing.relayY ∧ spacing.relayY ≤ 2 := by
  cases spacing <;> decide
private theorem stride_nonneg (spacing : ColumnSpacing) (i : Nat) : 0 ≤ spacing.stride * (i : Int) :=
  Int.mul_nonneg (by have := stride_min spacing; omega) (by omega)

private theorem col_succ (spacing : ColumnSpacing) (x : Int) (i : Nat) :
    columnXFor spacing x (i+1) = columnXFor spacing (x+spacing.stride) i := by
  simp [columnXFor, Int.mul_add]
  omega

def WritesFor (spacing : ColumnSpacing) (x y : Int) (w : Nat) (u v : Int) : Prop :=
  ∃ i : Nat, i < w ∧
    ((u = columnXFor spacing x i ∧ (v = y+4 ∨ v = y-1 ∨ v = y+1)) ∨
     (u = columnXFor spacing x i+1 ∧ y-4 ≤ v ∧ v ≤ y+1) ∨
     (u = columnXFor spacing x i+spacing.stride ∧ (v = y+spacing.relayY ∨ v = y-2 ∨ v = y+3)))

private theorem writes_succ (spacing : ColumnSpacing) (x y : Int) (w : Nat) (u v : Int) :
    WritesFor spacing x y (w+1) u v ↔ WritesFor spacing x y 1 u v ∨ WritesFor spacing (x+spacing.stride) y w u v := by
  constructor
  · rintro ⟨i, hi, place⟩
    cases i with
    | zero => exact .inl ⟨0, by decide, place⟩
    | succ i =>
      have same : columnXFor spacing x (i+1) = columnXFor spacing (x+spacing.stride) i := col_succ spacing x i
      exact .inr ⟨i, by dsimp [columnXFor] at *; omega, same ▸ place⟩
  · rintro (⟨i, hi, place⟩ | ⟨i, hi, place⟩)
    · exact ⟨i, by dsimp [columnXFor] at *; omega, place⟩
    · have same : columnXFor spacing (x+spacing.stride) i = columnXFor spacing x (i+1) := (col_succ spacing x i).symm
      exact ⟨i+1, by dsimp [columnXFor] at *; omega, same ▸ place⟩

private theorem writes_one (spacing : ColumnSpacing) (x y u v : Int) :
    WritesFor spacing x y 1 u v ↔
      (u = x ∧ (v = y+4 ∨ v = y-1 ∨ v = y+1)) ∨ (u = x+1 ∧ y-4 ≤ v ∧ v ≤ y+1) ∨
        (u = x+spacing.stride ∧ (v = y+spacing.relayY ∨ v = y-2 ∨ v = y+3)) := by
  constructor
  · rintro ⟨i, hi, place⟩
    have zero : i = 0 := by dsimp [columnXFor] at *; omega
    simpa [columnXFor, zero] using place
  · intro place
    exact ⟨0, by decide, by simpa [columnXFor] using place⟩

structure BandReadyFor (spacing : ColumnSpacing) (board : Board limits) (x y : Int) (w a acc : Nat) (b carry : Digit) : Prop where
  cursor : board.pos = (x,y)
  source : ∀ i : Nat, i < w → cell board (columnXFor spacing x i) (y-4) = some (digitGlyph (digitAt a i))
  accumulator : ∀ i : Nat, i ≤ w → cell board (columnXFor spacing x i) (y-3) =
    if i < w then some (digitGlyph (digitAt acc i)) else none
  multiplier : cell board x (y+spacing.relayY) = some (digitGlyph b)
  incoming : cell board x (y-2) = some (digitGlyph carry)
  fresh : ∀ u v, WritesFor spacing x y w u v → cell board u v = none

abbrev hasAccumulator : Sensor limits := .occupied accumulatorPort

def bandFor (spacing : ColumnSpacing) : Code limits := .sweep hasAccumulator (columnFor spacing) .stop

abbrev Writes := WritesFor .adjacent
abbrev BandReady := BandReadyFor .adjacent
def band : Code limits := bandFor .adjacent

private theorem append_sweep (guard : Sensor limits) (body : Code limits)
    {input middle out : Board limits} (seen : sees input guard = true)
    {a b : List (Action limits)} (first : Runs body input (middle,true) a)
    (later : Runs (.sweep guard body .stop) middle (out,true) b) :
    ∃ trace, Runs (.sweep guard body .stop) input (out,true) trace := by
  obtain ⟨fuel, trace, first⟩ := first
  obtain ⟨restFuel, restTrace, later⟩ := later
  have first := congrArg (Option.map (fun r : (Board limits × Bool) ×
    List (Action limits) × SkillModel.Trace (Code limits) => (r.1, r.2.2))) first
  have later := congrArg (Option.map (fun r : (Board limits × Bool) ×
    List (Action limits) × SkillModel.Trace (Code limits) => (r.1, r.2.2))) later
  rw [evaluate_forget] at first later
  have first := eval_stable (Nat.le_max_left fuel restFuel)
    (show eval fuel body input = some ((middle,true),trace) from first)
  have later := eval_stable (Nat.le_max_right fuel restFuel)
    (show eval restFuel (.sweep guard body .stop) middle = some ((out,true),restTrace) from later)
  have ran : eval (max fuel restFuel + 1) (.sweep guard body .stop) input =
      some ((out,true), test guard body :: (inside guard body trace ++ resumeAt guard body :: restTrace)) := by
    simp [eval, seen, first, later]
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  exact ⟨actions, _, _, labelled⟩

theorem decimal_column (a acc : Nat) (b c : Digit) :
    a * b.val + acc + c.val =
      (resultDigit (units a) b (units acc) c).val +
        10 * (a/10 * b.val + acc/10 + (nextCarry (units a) b (units acc) c).val) := by
  have left := Nat.mod_add_div a 10
  have right := Nat.mod_add_div acc 10
  have value := column_value (units a) b (units acc) c
  simp only [units] at value
  have shifted : a * b.val = (a % 10) * b.val + 10 * (a/10 * b.val) := by
    calc
      a * b.val = (a % 10 + 10 * (a / 10)) * b.val := congrArg (· * b.val) left.symm
      _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
  rw [shifted, Nat.mul_add, Nat.mul_add]
  simp only [units]
  omega

private theorem decimal_cons (digit : Digit) (tail : Nat) :
    digitAt (digit.val + 10 * tail) 0 = digit ∧
      ∀ i : Nat, digitAt (digit.val + 10 * tail) (i+1) = digitAt tail i := by
  constructor
  · simp only [digitAt_zero, units]
    apply Fin.ext
    simp only
    have bound := digit.isLt
    omega
  · intro i
    rw [digitAt_succ]
    have eq : (digit.val + 10 * tail) / 10 = tail := by have := digit.isLt; omega
    rw [eq]

/-- The new accumulator contains the low digits of one multiply-and-add pass.
The next band also receives a copy of every multiplicand digit one place to the east. -/
theorem bandFor_runs (spacing : ColumnSpacing) (w : Nat) (board : Board limits) (x y : Int) (a acc : Nat) (b c : Digit)
    (ready : BandReadyFor spacing board x y w a acc b c) :
    ∃ out actions, Runs (bandFor spacing) board (out,true) actions ∧ out.pos = (columnXFor spacing x w,y) ∧
      (∀ i : Nat, i < w → cell out (columnXFor spacing x i) (y+4) =
        some (digitGlyph (digitAt (a*b.val+acc+c.val) i))) ∧
      (∀ i : Nat, i < w → cell out (columnXFor spacing x (i+1)) (y+3) =
        some (digitGlyph (digitAt a i))) ∧
      (∀ u v, ¬ WritesFor spacing x y w u v → cell out u v = cell board u v) := by
  induction w generalizing board x a acc c with
  | zero =>
    have blank : sample board accumulatorPort = none := by
      simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg, columnXFor] using ready.accumulator 0 (Nat.zero_le _)
    refine ⟨board, [.sweepTest hasAccumulator false], ⟨2, [test hasAccumulator (columnFor spacing)], ?_⟩,
      by simpa [columnXFor] using ready.cursor, by dsimp [columnXFor] at *; omega, by dsimp [columnXFor] at *; omega, fun _ _ _ => rfl⟩
    simp [bandFor, evaluate, sees, blank]
  | succ w ih =>
    have minStride := stride_min spacing
    have relay : spacing.relayY = 0 ∨ spacing.relayY = 2 := by cases spacing <;> decide
    have fresh : ∀ target ∈ targetsFor spacing, sample board target = none := by
      intro target inside
      change cell board (shift board.pos target.val).1 (shift board.pos target.val).2 = none
      apply ready.fresh
      rw [writes_succ spacing]
      apply Or.inl
      rw [writes_one spacing]
      have shape := target_shape_for spacing target inside
      simp only [shift, ready.cursor]
      omega
    have present := ready.accumulator 0 (Nat.zero_le _)
    simp only [Nat.zero_lt_succ, ite_true, digitAt_zero, columnXFor, Int.natCast_zero, Int.mul_zero, Int.add_zero] at present
    obtain ⟨mid, front, first, atMid, marked⟩ :=
      columnFor_runs spacing board x y (units a) b (units acc) c ready.cursor
        (by simpa [digitAt_zero, columnXFor] using ready.source 0 (by dsimp [columnXFor] at *; omega))
        ready.multiplier present ready.incoming fresh
    have frame (u v : Int) (outside : ¬ WritesFor spacing x y 1 u v) : cell mid u v = cell board u v := by
      rw [writes_one spacing] at outside
      rw [marked]
      simp only [Prod.mk.injEq]
      simp only [ite_eq_right (show ¬ (u = x+spacing.stride ∧ v = y+spacing.relayY) by omega),
        ite_eq_right (show ¬ (u = x+spacing.stride ∧ v = y+3) by omega),
        ite_eq_right (show ¬ (u = x+spacing.stride ∧ v = y-2) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y+1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y) by omega),
        ite_eq_right (show ¬ (u = x ∧ v = y+4) by omega),
        ite_eq_right (show ¬ (u = x ∧ v = y+1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-2) by omega),
        ite_eq_right (show ¬ (u = x ∧ v = y-1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-3) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-4) by omega)]
    have colX (i : Nat) : columnXFor spacing (x+spacing.stride) i = columnXFor spacing x (i+1) := (col_succ spacing x i).symm
    have valid : BandReadyFor spacing mid (x+spacing.stride) y w (a/10) (acc/10) b
        (nextCarry (units a) b (units acc) c) := by
      constructor
      · exact atMid
      · intro i hi
        have nonneg := stride_nonneg spacing i
        rw [frame _ _ (by rw [writes_one spacing]; dsimp [columnXFor]; omega), colX]
        simpa only [digitAt_succ] using ready.source (i+1) (by dsimp [columnXFor] at *; omega)
      · intro i hi
        have nonneg := stride_nonneg spacing i
        rw [frame _ _ (by rw [writes_one spacing]; dsimp [columnXFor]; omega), colX]
        simpa only [digitAt_succ, Nat.succ_lt_succ_iff] using ready.accumulator (i+1) (by omega)
      · simp [marked]
      · simp [marked, show y-2 ≠ y+spacing.relayY by omega, show y-2 ≠ y+3 by omega]
      · intro u v written
        rw [frame _ _ ?_]
        · exact ready.fresh u v ((writes_succ spacing x y w u v).2 (.inr written))
        · obtain ⟨i, _, place⟩ := written
          rw [writes_one spacing]
          have nonneg := stride_nonneg spacing i
          dsimp [columnXFor] at place
          omega
    obtain ⟨out, rest, later, atOut, results, shifted, unchanged⟩ :=
      ih mid (x+spacing.stride) (a/10) (acc/10) _ valid
    have seen : sees board hasAccumulator = true := by
      have loaded : sample board accumulatorPort = some (digitGlyph (units acc)) := by
        simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg, columnXFor] using present
      simp [sees, loaded]
    obtain ⟨actions, ran⟩ := append_sweep hasAccumulator (columnFor spacing) seen first later
    refine ⟨out, actions, ran, ?_, ?_, ?_, ?_⟩
    · simpa only [colX] using atOut
    · intro i hi
      cases i with
      | zero =>
        have outside : ¬ WritesFor spacing (x+spacing.stride) y w x (y+4) := by
          rintro ⟨i, _, place⟩
          have nonneg := stride_nonneg spacing i
          dsimp [columnXFor] at place
          omega
        have head := (decimal_cons (resultDigit (units a) b (units acc) c)
          (a/10*b.val + acc/10 + (nextCarry (units a) b (units acc) c).val)).1
        simp only [columnXFor, Int.natCast_zero, Int.mul_zero, Int.add_zero]
        rw [unchanged _ _ outside, decimal_column a acc b c, head]
        simp [marked, show x ≠ x+1 by omega, show x ≠ x+spacing.stride by omega, show y+4 ≠ y+1 by omega]
      | succ i =>
        rw [← colX i, results _ (by omega), decimal_column a acc b c, (decimal_cons _ _).2]
    · intro i hi
      cases i with
      | zero =>
        have outside : ¬ WritesFor spacing (x+spacing.stride) y w (x+spacing.stride) (y+3) := by
          rintro ⟨i, _, place⟩
          have nonneg := stride_nonneg spacing i
          dsimp [columnXFor] at place
          omega
        have same : columnXFor spacing x 1 = x+spacing.stride := by simp [columnXFor]
        rw [same, unchanged _ _ outside, digitAt_zero]
        simp [marked, show y+3 ≠ y+spacing.relayY by omega]
      | succ i =>
        rw [← colX (i+1), shifted _ (by omega), digitAt_succ]
    · intro u v outside
      rw [writes_succ spacing] at outside
      rw [unchanged _ _ (fun h => outside (.inr h)), frame _ _ (fun h => outside (.inl h))]

theorem band_runs (w : Nat) (board : Board limits) (x y : Int) (a acc : Nat) (b c : Digit)
    (ready : BandReady board x y w a acc b c) :
    ∃ out actions, Runs band board (out,true) actions ∧ out.pos = (columnX x w,y) ∧
      (∀ i : Nat, i < w → cell out (columnX x i) (y+4) =
        some (digitGlyph (digitAt (a*b.val+acc+c.val) i))) ∧
      (∀ i : Nat, i < w → cell out (columnX x (i+1)) (y+3) =
        some (digitGlyph (digitAt a i))) ∧
      (∀ u v, ¬ Writes x y w u v → cell out u v = cell board u v) :=
  bandFor_runs .adjacent w board x y a acc b c ready

end Grade4.InkMultiply
