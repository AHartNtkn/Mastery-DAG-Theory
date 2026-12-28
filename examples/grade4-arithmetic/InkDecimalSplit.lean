import InkPlaces
import InkDecimalNotation

/-! A fraction over ten or a hundred becomes a decimal by writing its digits in two places: those
below the one in the denominator are the decimal places, and the rest are the whole number. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkDecimalSplit

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkPlaces

private abbrev zeroPlace : Sensor limits := .isGlyph placePort (digitGlyph 0)
private abbrev wholePort := offset 0 3

private def wholeTable : Recollection limits :=
  ⟨wholePort, [sourcePort], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) (id : Digit → Digit), by simp [unaryRows]⟩

private def wholeStep : Code limits := .inferAt wholeTable (.move east .stop)

/-- Copy the digits over the zeros of the denominator to one row, and the others to the row below. -/
def program : Code limits :=
  append (.sweep zeroPlace (digitStep id) .stop) (.sweep hasDigit wholeStep .stop)

private theorem copy_runs (table : Recollection limits) (port : Offset limits) (board : Board limits) (digit : Digit)
    (target : table.target = port) (inputs : table.inputs = [sourcePort])
    (items : table.items = unaryRows (by decide) (by decide) (id : Digit → Digit))
    (seen : sample board sourcePort = some (digitGlyph digit)) (fresh : sample board port = none) :
    ∃ actions, Runs (.inferAt table (.move east .stop)) board
      (moveBy east (write board port (digitGlyph digit)), true) actions := by
  have filled : fill table board = some (write board port (digitGlyph digit)) := by
    rw [← target]
    refine unary_fill (apply := (id : Digit → Digit)) items (by rw [target]; exact fresh) ?_
    rw [inputs]
    change (do let d ← sample board sourcePort; some [d]) = _
    rw [seen]
    rfl
  exact ⟨_, ⟨3, [lookup table, walk], by simp only [evaluate, filled, bind, Option.bind, pure]; rfl⟩⟩

/-- What the finished sheet shows. -/
def Split (n e : Nat) (output : Board limits) : Prop :=
  let length := (decimalColumns n (10 ^ e)).length
  e < length ∧ output.pos = ((length : Int), 4) ∧
  (∀ i : Nat, i < e → output.ink ((i : Int), 8) = some (digitGlyph (InkMultiply.digitAt n i))) ∧
  output.ink ((e : Int), 8) = none ∧
  (∀ i : Nat, e ≤ i → i < length → output.ink ((i : Int), 7) = some (digitGlyph (InkMultiply.digitAt n i))) ∧
  output.ink ((e : Int) - 1, 7) = none

theorem split_runs (n e : Nat) :
    ∃ output actions, Runs program (displayColumns (decimalColumns n (10 ^ e))) (output, true) actions ∧
      Split n e output := by
  let columns := decimalColumns n (10 ^ e)
  let input := displayColumns columns
  obtain ⟨fits, one, zeroes⟩ := denominator_columns n e
  change e < columns.length at fits
  have cell (i : Nat) (inside : i < columns.length) :
      columns[i]? = some (InkMultiply.digitAt n i, InkMultiply.digitAt (10 ^ e) i) :=
    InkDecimalNotation.columns_length n (10 ^ e) i inside
  have top (i : Nat) (inside : i < columns.length) :
      input.ink ((i : Int), 0) = some (digitGlyph (InkMultiply.digitAt n i)) := by
    simp [input, displayColumns, displayRows, cell i inside, show ¬(i : Int) < 0 by omega]
  have past : input.ink ((columns.length : Int), 0) = none := by
    simp [input, displayColumns, displayRows, show ¬(columns.length : Int) < 0 by omega]
  have under (i : Nat) : input.ink ((i : Int), 1) = ((columns[i]?).map Prod.snd).map digitGlyph := by
    simp [input, displayColumns, displayRows, show ¬(i : Int) < 0 by omega, Function.comp_def]
  have blank (u v : Int) (row : v = 7 ∨ v = 8) : input.ink (u, v) = none := by
    rcases row with rfl | rfl <;> simp [input, displayColumns, displayRows]
  let after (i j : Nat) : Site → Option (Glyph limits) := fun site =>
    if site.2 = 8 ∧ 0 ≤ site.1 ∧ site.1 < (i : Int) then some (digitGlyph (InkMultiply.digitAt n site.1.toNat))
    else if site.2 = 7 ∧ (e : Int) ≤ site.1 ∧ site.1 < (j : Int) then
      some (digitGlyph (InkMultiply.digitAt n site.1.toNat))
    else input.ink site
  have low : ∃ output actions, Runs (.sweep zeroPlace (digitStep id) .stop) input (output, true) actions ∧
      output.pos = ((e : Int), 4) ∧ output.ink = after e e := by
    refine sweep_runs zeroPlace (digitStep id)
      (fun i board => board.pos = ((i : Int), 4) ∧ board.ink = after i e) e ?_ ?_ input ⟨rfl, ?_⟩
    · rintro i less ⟨ink, pos⟩ ⟨rfl, rfl⟩
      have seen : sample (⟨after i e, ((i : Int), 4)⟩ : Board limits) sourcePort =
          some (digitGlyph (InkMultiply.digitAt n i)) := by
        simpa [sample, shift, after] using top i (by omega)
      have fresh : sample (⟨after i e, ((i : Int), 4)⟩ : Board limits) outputPort = none := by
        simpa [sample, shift, after] using blank i 8 (.inr rfl)
      obtain ⟨actions, ran⟩ := copy_runs (digitTable id) outputPort _ _ rfl rfl rfl seen fresh
      refine ⟨?_, _, actions, ran, ?_, ?_⟩
      · have here : sample (⟨after i e, ((i : Int), 4)⟩ : Board limits) placePort = some (digitGlyph 0) := by
          have zero := under i
          rw [zeroes i less] at zero
          simpa [sample, shift, after] using zero
        simp [sees, here]
      · simp [moveBy, write, shift]
      · funext ⟨u, v⟩
        simp only [moveBy, write, shift, after]
        by_cases here : (u, v) = ((i : Int), 8)
        · cases here
          rw [ite_eq_left (by simp), ite_eq_left (by omega), Int.toNat_natCast]
        · simp only [Prod.mk.injEq] at here
          rw [ite_eq_right (by simpa using here)]
          by_cases row : v = 8 ∧ 0 ≤ u ∧ u < (i : Int)
          · rw [ite_eq_left row, ite_eq_left ⟨row.1, row.2.1, by omega⟩]
          · rw [ite_eq_right row]
            exact (ite_eq_right (by omega)).symm
    · rintro ⟨ink, pos⟩ ⟨rfl, rfl⟩
      have here : sample (⟨after e e, ((e : Int), 4)⟩ : Board limits) placePort = some (digitGlyph 1) := by
        have unit := under e
        rw [one] at unit
        simpa [sample, shift, after] using unit
      change (sample _ placePort == some (digitGlyph 0)) = false
      rw [here]
      decide
    · funext ⟨u, v⟩
      simp only [after]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨middle, lowActions, lowRun, middlePos, middleInk⟩ := low
  have high : ∃ output actions, Runs (.sweep hasDigit wholeStep .stop) middle (output, true) actions ∧
      output.pos = (((e + (columns.length - e) : Nat) : Int), 4) ∧ output.ink = after e (e + (columns.length - e)) := by
    refine sweep_runs hasDigit wholeStep
      (fun i board => board.pos = (((e + i : Nat) : Int), 4) ∧ board.ink = after e (e + i))
      (columns.length - e) ?_ ?_ middle ⟨middlePos, middleInk⟩
    · rintro i less ⟨ink, pos⟩ ⟨rfl, rfl⟩
      have seen : sample (⟨after e (e + i), (((e + i : Nat) : Int), 4)⟩ : Board limits) sourcePort =
          some (digitGlyph (InkMultiply.digitAt n (e + i))) := by
        have := top (e + i) (by omega)
        simpa [sample, shift, after] using this
      have fresh : sample (⟨after e (e + i), (((e + i : Nat) : Int), 4)⟩ : Board limits) wholePort = none := by
        simpa [sample, shift, after] using blank ((e + i : Nat) : Int) 7 (.inl rfl)
      obtain ⟨actions, ran⟩ := copy_runs wholeTable wholePort _ _ rfl rfl rfl seen fresh
      refine ⟨by change (sample _ sourcePort).isSome = true; rw [seen]; rfl, _, actions, ran, ?_, ?_⟩
      · simp [moveBy, write, shift]; omega
      · funext ⟨u, v⟩
        simp only [moveBy, write, shift, after]
        by_cases here : (u, v) = (((e + i : Nat) : Int), 7)
        · cases here
          rw [ite_eq_left (by simp), ite_eq_right (by omega), ite_eq_left (by omega), Int.toNat_natCast]
        · simp only [Prod.mk.injEq] at here
          rw [ite_eq_right (by simpa using here)]
          split
          · rfl
          · by_cases row : v = 7 ∧ (e : Int) ≤ u ∧ u < ((e + i : Nat) : Int)
            · rw [ite_eq_left row, ite_eq_left (by omega)]
            · rw [ite_eq_right row, ite_eq_right (by omega)]
    · rintro ⟨ink, pos⟩ ⟨rfl, rfl⟩
      have here : sample (⟨after e (e + (columns.length - e)), (((e + (columns.length - e) : Nat) : Int), 4)⟩ :
          Board limits) sourcePort = none := by
        rw [show e + (columns.length - e) = columns.length by omega]
        simpa [sample, shift, after] using past
      change (sample _ sourcePort).isSome = false
      rw [here]
      rfl
  obtain ⟨output, highActions, highRun, pos, ink⟩ := high
  obtain ⟨actions, ran⟩ := runs_then ⟨lowActions, lowRun⟩ ⟨highActions, highRun⟩
  rw [show e + (columns.length - e) = columns.length by omega] at pos ink
  have holds (u v : Int) : output.ink (u, v) =
      if v = 8 ∧ 0 ≤ u ∧ u < (e : Int) then some (digitGlyph (InkMultiply.digitAt n u.toNat))
      else if v = 7 ∧ (e : Int) ≤ u ∧ u < (columns.length : Int) then
        some (digitGlyph (InkMultiply.digitAt n u.toNat)) else input.ink (u, v) := by rw [ink]
  refine ⟨output, actions, ran, fits, pos, ?_, ?_, ?_, ?_⟩
  · intro i less
    rw [holds, ite_eq_left (by omega), Int.toNat_natCast]
  · rw [holds, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact blank _ _ (.inr rfl)
  · intro i above inside
    rw [holds, ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega, by exact Int.ofNat_lt.mpr inside⟩,
      Int.toNat_natCast]
  · rw [holds, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact blank _ _ (.inl rfl)

end Grade4.InkDecimalSplit
