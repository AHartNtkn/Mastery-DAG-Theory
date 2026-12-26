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

abbrev columnX (x : Int) (i : Nat) := x + 2 * (i : Int)

def Writes (x y : Int) (w : Nat) (u v : Int) : Prop :=
  ∃ i : Nat, i < w ∧
    ((u = columnX x i ∧ (v = y+4 ∨ v = y-1 ∨ v = y+1)) ∨
     (u = columnX x i+1 ∧ y-4 ≤ v ∧ v ≤ y+1) ∨
     (u = columnX x i+2 ∧ (v = y ∨ v = y-2 ∨ v = y+3)))

private theorem writes_succ (x y : Int) (w : Nat) (u v : Int) :
    Writes x y (w+1) u v ↔ Writes x y 1 u v ∨ Writes (x+2) y w u v := by
  constructor
  · rintro ⟨i, hi, place⟩
    cases i with
    | zero => exact .inl ⟨0, by decide, place⟩
    | succ i =>
      have same : columnX x (i+1) = columnX (x+2) i := by dsimp [columnX] at *; omega
      exact .inr ⟨i, by dsimp [columnX] at *; omega, same ▸ place⟩
  · rintro (⟨i, hi, place⟩ | ⟨i, hi, place⟩)
    · exact ⟨i, by dsimp [columnX] at *; omega, place⟩
    · have same : columnX (x+2) i = columnX x (i+1) := by dsimp [columnX] at *; omega
      exact ⟨i+1, by dsimp [columnX] at *; omega, same ▸ place⟩

private theorem writes_one (x y u v : Int) :
    Writes x y 1 u v ↔
      (u = x ∧ (v = y+4 ∨ v = y-1 ∨ v = y+1)) ∨ (u = x+1 ∧ y-4 ≤ v ∧ v ≤ y+1) ∨
        (u = x+2 ∧ (v = y ∨ v = y-2 ∨ v = y+3)) := by
  constructor
  · rintro ⟨i, hi, place⟩
    have zero : i = 0 := by dsimp [columnX] at *; omega
    simpa [columnX, zero] using place
  · intro place
    exact ⟨0, by decide, by simpa [columnX] using place⟩

structure BandReady (board : Board limits) (x y : Int) (w a acc : Nat) (b carry : Digit) : Prop where
  cursor : board.pos = (x,y)
  source : ∀ i : Nat, i < w → cell board (columnX x i) (y-4) = some (digitGlyph (digitAt a i))
  accumulator : ∀ i : Nat, cell board (columnX x i) (y-3) =
    if i < w then some (digitGlyph (digitAt acc i)) else none
  multiplier : cell board x y = some (digitGlyph b)
  incoming : cell board x (y-2) = some (digitGlyph carry)
  fresh : ∀ u v, Writes x y w u v → cell board u v = none

abbrev hasAccumulator : Sensor limits := .occupied accumulatorPort

def band : Code limits := .sweep hasAccumulator column .stop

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
theorem band_runs (w : Nat) (board : Board limits) (x y : Int) (a acc : Nat) (b c : Digit)
    (ready : BandReady board x y w a acc b c) :
    ∃ out actions, Runs band board (out,true) actions ∧ out.pos = (columnX x w,y) ∧
      (∀ i : Nat, i < w → cell out (columnX x i) (y+4) =
        some (digitGlyph (digitAt (a*b.val+acc+c.val) i))) ∧
      (∀ i : Nat, i < w → cell out (columnX x (i+1)) (y+3) =
        some (digitGlyph (digitAt a i))) ∧
      (∀ u v, ¬ Writes x y w u v → cell out u v = cell board u v) := by
  induction w generalizing board x a acc c with
  | zero =>
    have blank : sample board accumulatorPort = none := by
      simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg, columnX] using ready.accumulator 0
    refine ⟨board, [.sweepTest hasAccumulator false], ⟨2, [test hasAccumulator column], ?_⟩,
      by simpa [columnX] using ready.cursor, by dsimp [columnX] at *; omega, by dsimp [columnX] at *; omega, fun _ _ _ => rfl⟩
    simp [band, evaluate, sees, blank]
  | succ w ih =>
    have fresh : ∀ target ∈ targets, sample board target = none := by
      intro target inside
      change cell board (shift board.pos target.val).1 (shift board.pos target.val).2 = none
      apply ready.fresh
      rw [writes_succ]
      apply Or.inl
      rw [writes_one]
      have shape := target_shape target inside
      simp only [shift, ready.cursor]
      omega
    have present := ready.accumulator 0
    simp only [Nat.zero_lt_succ, ite_true, digitAt_zero, columnX, Int.natCast_zero, Int.mul_zero, Int.add_zero] at present
    obtain ⟨mid, front, first, atMid, marked⟩ :=
      column_runs board x y (units a) b (units acc) c ready.cursor
        (by simpa [digitAt_zero, columnX] using ready.source 0 (by dsimp [columnX] at *; omega))
        ready.multiplier present ready.incoming fresh
    have frame (u v : Int) (outside : ¬ Writes x y 1 u v) : cell mid u v = cell board u v := by
      rw [writes_one] at outside
      rw [marked]
      simp only [Prod.mk.injEq]
      simp only [ite_eq_right (show ¬ (u = x+2 ∧ v = y) by omega),
        ite_eq_right (show ¬ (u = x+2 ∧ v = y+3) by omega),
        ite_eq_right (show ¬ (u = x+2 ∧ v = y-2) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y+1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y) by omega),
        ite_eq_right (show ¬ (u = x ∧ v = y+4) by omega),
        ite_eq_right (show ¬ (u = x ∧ v = y+1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-2) by omega),
        ite_eq_right (show ¬ (u = x ∧ v = y-1) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-3) by omega),
        ite_eq_right (show ¬ (u = x+1 ∧ v = y-4) by omega)]
    have colX (i : Nat) : columnX (x+2) i = columnX x (i+1) := by dsimp [columnX] at *; omega
    have valid : BandReady mid (x+2) y w (a/10) (acc/10) b
        (nextCarry (units a) b (units acc) c) := by
      constructor
      · exact atMid
      · intro i hi
        rw [frame _ _ (by rw [writes_one]; dsimp [columnX]; omega), colX]
        simpa only [digitAt_succ] using ready.source (i+1) (by dsimp [columnX] at *; omega)
      · intro i
        rw [frame _ _ (by rw [writes_one]; dsimp [columnX]; omega), colX]
        simpa only [digitAt_succ, Nat.succ_lt_succ_iff] using ready.accumulator (i+1)
      · simp [marked]
      · simp [marked, show y-2 ≠ y by dsimp [columnX] at *; omega, show y-2 ≠ y+3 by dsimp [columnX] at *; omega]
      · intro u v written
        rw [frame _ _ ?_]
        · exact ready.fresh u v ((writes_succ x y w u v).2 (.inr written))
        · obtain ⟨i, _, place⟩ := written
          rw [writes_one]
          dsimp [columnX] at place
          omega
    obtain ⟨out, rest, later, atOut, results, shifted, unchanged⟩ :=
      ih mid (x+2) (a/10) (acc/10) _ valid
    have seen : sees board hasAccumulator = true := by
      have loaded : sample board accumulatorPort = some (digitGlyph (units acc)) := by
        simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg, columnX] using present
      simp [sees, loaded]
    obtain ⟨actions, ran⟩ := append_sweep hasAccumulator column seen first later
    refine ⟨out, actions, ran, ?_, ?_, ?_, ?_⟩
    · simpa only [colX] using atOut
    · intro i hi
      cases i with
      | zero =>
        have outside : ¬ Writes (x+2) y w x (y+4) := by
          rintro ⟨i, _, place⟩
          dsimp [columnX] at place
          omega
        have head := (decimal_cons (resultDigit (units a) b (units acc) c)
          (a/10*b.val + acc/10 + (nextCarry (units a) b (units acc) c).val)).1
        simp only [columnX, Int.natCast_zero, Int.mul_zero, Int.add_zero]
        rw [unchanged _ _ outside, decimal_column a acc b c, head]
        simp [marked, show x ≠ x+1 by omega, show x ≠ x+2 by omega, show y+4 ≠ y+1 by omega]
      | succ i =>
        rw [← colX i, results _ (by omega), decimal_column a acc b c, (decimal_cons _ _).2]
    · intro i hi
      cases i with
      | zero =>
        have outside : ¬ Writes (x+2) y w (x+2) (y+3) := by
          rintro ⟨i, _, place⟩
          dsimp [columnX] at place
          omega
        have same : columnX x 1 = x+2 := by rfl
        rw [same, unchanged _ _ outside, digitAt_zero]
        simp [marked, show y+3 ≠ y by dsimp [columnX] at *; omega]
      | succ i =>
        rw [← colX (i+1), shifted _ (by omega), digitAt_succ]
    · intro u v outside
      rw [writes_succ] at outside
      rw [unchanged _ _ (fun h => outside (.inr h)), frame _ _ (fun h => outside (.inl h))]

end Grade4.InkMultiply
