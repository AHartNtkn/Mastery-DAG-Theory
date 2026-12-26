import InkGcd

/-! Row facts for reading and copying the operands of a Euclidean step. -/

set_option autoImplicit false

namespace Grade4.InkGcd
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

/-- A finite eastward digit row with blank cells on both sides. -/
def DigitRow (board : Board limits) (x y : Int) (digits : List Digit) : Prop :=
  ∀ u : Int, board.ink (u,y) =
    if x ≤ u then digits[(u-x).toNat]?.map digitGlyph else none

theorem DigitRow.cell {board : Board limits} {x y : Int} {digits : List Digit}
    (row : DigitRow board x y digits) (i : Nat) :
    board.ink (x+i,y) = digits[i]?.map digitGlyph := by
  rw [row]
  simp [show x ≤ x+(i : Int) by omega, show x+(i : Int)-x = i by omega]

theorem DigitRow.before {board : Board limits} {x y : Int} {digits : List Digit}
    (row : DigitRow board x y digits) (u : Int) (before : u < x) :
    board.ink (u,y) = none := by
  rw [row, ite_eq_right (by omega)]

theorem DigitRow.after {board : Board limits} {x y : Int} {digits : List Digit}
    (row : DigitRow board x y digits) (u : Int) (after : x+(digits.length : Int) ≤ u) :
    board.ink (u,y) = none := by
  rw [row]
  simp [show x ≤ u by omega, List.getElem?_eq_none (show digits.length ≤ (u-x).toNat by omega)]

theorem DigitRow.reverseCell {board : Board limits} {x y : Int} {digits : List Digit}
    (row : DigitRow board x y digits) (i : Nat) :
    board.ink (x+(digits.length : Int)-1-(i : Int),y) =
      digits.reverse[i]?.map digitGlyph := by
  by_cases inside : i < digits.length
  · let j := digits.length - 1 - i
    have location : x+(digits.length : Int)-1-(i : Int) = x+(j : Int) := by
      dsimp [j]
      omega
    have bounds : j < digits.length := by dsimp [j]; omega
    rw [location, row.cell j, List.getElem?_eq_getElem bounds,
      List.getElem?_eq_getElem (by simpa using inside), List.getElem_reverse]
  · rw [row.before _ (by omega), List.getElem?_eq_none (by simp; omega)]
    rfl

theorem DigitRow.congr {board next : Board limits} {x y : Int} {digits : List Digit}
    (row : DigitRow board x y digits) (unchanged : ∀ u, next.ink (u,y) = board.ink (u,y)) :
    DigitRow next x y digits := fun u => (unchanged u).trans (row u)

/-- A westward scan on the preceding digit stops at the left edge. -/
theorem rewind_row_runs (board : Board limits) (x y dy : Int) (digits : List Digit)
    (port : Offset limits) (address : port.val = (-1,dy)) (i : Nat)
    (inside : i ≤ digits.length) (cursor : board.pos = (x+(i : Int),y))
    (row : DigitRow board x (y+dy) digits) :
    ∃ out actions, Runs (scan port west) board (out,true) actions ∧
      out.ink = board.ink ∧ out.pos = (x,y) := by
  have sensed (j : Nat) (within : j ≤ i) :
      sees { board with pos := along board.pos west j } (.occupied port) = decide (j < i) := by
    change (board.ink (shift (along board.pos west j) port.val)).isSome = _
    rw [address]
    by_cases lt : j < i
    · let k := i-j-1
      have loc : shift (along board.pos west j) (-1,dy) = (x+(k : Int),y+dy) := by
        simp [along, shift, cursor, k] <;> omega
      rw [loc, row.cell k, List.getElem?_eq_getElem (show k < digits.length by dsimp [k]; omega)]
      simp [lt]
    · have loc : shift (along board.pos west j) (-1,dy) = (x-1,y+dy) := by
        simp [along, shift, cursor] <;> omega
      rw [loc, row.before _ (by omega)]
      simp [lt]
  obtain ⟨out, actions, ran, ink, pos⟩ := scan_runs (.occupied port) west board i sensed
  refine ⟨out, actions, ran, ink, ?_⟩
  simp [pos, along, shift, cursor] <;> omega

/-- Copy a whole right-facing operand row and return to its left end. -/
theorem copy_right_row_runs (board : Board limits) (x y : Int) (digits : List Digit)
    (source target : Offset limits) (different : target ≠ source)
    (aligned : source.val.1 = 0) (targetAligned : target.val.1 = 0)
    (parallel : source.val.2 ≠ target.val.2) (transform : Digit → Digit)
    (cursor : board.pos = (x,y))
    (sourceRow : DigitRow board x (y+source.val.2) digits)
    (targetRow : ∀ u, board.ink (u,y+target.val.2) = none) :
    ∃ out actions, Runs (copyRightRow source target different transform) board (out,true) actions ∧
      out.pos = (x,y) ∧ DigitRow out x (y+target.val.2) (digits.map transform) ∧
      (∀ u v, v ≠ y+target.val.2 → out.ink (u,v) = board.ink (u,v)) := by
  have address (port : Offset limits) (zero : port.val.1 = 0) (i : Nat) :
      shift (along board.pos east i) port.val = (x+(i : Int), y+port.val.2) := by
    simp [along, shift, cursor, zero]
  obtain ⟨right, front, ran, point, wrote, frame⟩ :=
    transferRow_runs source target different east rfl parallel transform board digits
      (fun i => by rw [address source aligned]; exact sourceRow.cell i)
      (fun i _ => by rw [address target targetAligned]; exact targetRow _)
  have frameRow (u v : Int) (elsewhere : v ≠ y+target.val.2) :
      right.ink (u,v) = board.ink (u,v) := by
    apply frame
    intro i hi equal
    rw [address target targetAligned] at equal
    exact elsewhere (congrArg Prod.snd equal)
  have rightRow := sourceRow.congr (fun u => frameRow u _ (by omega))
  obtain ⟨out, rest, back, ink, pos⟩ :=
    rewind_row_runs right x y source.val.2 digits
      (offset (-1) source.val.2 (by exact ⟨by decide, source.property.2⟩)) rfl digits.length
      (Nat.le_refl _) (by simp [point, along, cursor, shift]) rightRow
  obtain ⟨actions, combined⟩ := runs_then ⟨front, ran⟩ ⟨rest, back⟩
  refine ⟨out, actions, combined, pos, ?_, fun u v h => by rw [ink, frameRow u v h]⟩
  intro u
  rw [ink]
  by_cases left : x ≤ u
  · let i := (u-x).toNat
    have location : u = x+(i : Int) := by dsimp [i]; omega
    rw [ite_eq_left left]
    change right.ink (u,y+target.val.2) = (digits.map transform)[i]?.map digitGlyph
    by_cases within : i < digits.length
    · rw [location, ← address target targetAligned, wrote _ within]
      simp [List.getElem?_map, Option.map_map]
    · rw [frame, targetRow, List.getElem?_eq_none (by simp; omega)]
      · rfl
      · intro j hj equal
        rw [address target targetAligned] at equal
        have columns := congrArg Prod.fst equal
        change u = x+(j : Int) at columns
        omega
  · rw [ite_eq_right left, frame, targetRow]
    intro j hj equal
    rw [address target targetAligned] at equal
    have columns := congrArg Prod.fst equal
    change u = x+(j : Int) at columns
    omega

/-- Copy a row from right to left, with a one-time horizontal displacement. -/
theorem copy_west_row_runs (board : Board limits) (x y : Int) (digits : List Digit)
    (source target : Offset limits) (different : target ≠ source)
    (aligned : source.val.1 = 0) (parallel : source.val.2 ≠ target.val.2)
    (cursor : board.pos = (x+(digits.length : Int)-1,y))
    (sourceRow : DigitRow board x (y+source.val.2) digits)
    (targetFresh : ∀ u, board.ink (u,y+target.val.2) = none) :
    ∃ out actions, Runs (transferRow source target different west) board (out,true) actions ∧
      out.pos = (x-1,y) ∧
      DigitRow out (x+target.val.1) (y+target.val.2) digits ∧
      (∀ u v, v ≠ y+target.val.2 → out.ink (u,v) = board.ink (u,v)) := by
  have address (port : Offset limits) (i : Nat) :
      shift (along board.pos west i) port.val =
        (x+(digits.length : Int)-1-(i : Int)+port.val.1, y+port.val.2) := by
    simp [along, shift, cursor, Int.sub_eq_add_neg, Int.add_assoc]
  have reads (i : Nat) :
      board.ink (shift (along board.pos west i) source.val) =
        digits.reverse[i]?.map digitGlyph := by
    rw [address, aligned, Int.add_zero]
    exact sourceRow.reverseCell i
  obtain ⟨out, actions, ran, position, wrote, frame⟩ :=
    transferRow_runs source target different west rfl parallel id board digits.reverse reads
      (fun i _ => by rw [address]; exact targetFresh _)
  refine ⟨out, actions, ran, ?_, ?_, ?_⟩
  · simp [position, along, shift, cursor] <;> omega
  · intro u
    by_cases left : x+target.val.1 ≤ u
    · let j := (u-(x+target.val.1)).toNat
      rw [ite_eq_left left]
      change out.ink (u,y+target.val.2) = digits[j]?.map digitGlyph
      have loc : u = x+(j : Int)+target.val.1 := by dsimp [j]; omega
      by_cases within : j < digits.length
      · let i := digits.length-1-j
        have bound : i < digits.reverse.length := by simp [i]; omega
        have uAt : x+(digits.length : Int)-1-(i : Int)+target.val.1 = u := by
          dsimp [i]
          omega
        have value := wrote i bound
        rw [address, uAt, List.getElem?_eq_getElem bound, List.getElem_reverse] at value
        have index : digits.length - 1 - i = j := by dsimp [i]; omega
        simpa [index, List.getElem?_eq_getElem within] using value
      · rw [frame, targetFresh, List.getElem?_eq_none (by omega)]
        · rfl
        · intro i bound same
          rw [address] at same
          have cols := congrArg Prod.fst same
          change u = x+(digits.length : Int)-1-(i : Int)+target.val.1 at cols
          omega
    · rw [ite_eq_right left, frame, targetFresh]
      intro i bound same
      rw [address] at same
      have cols := congrArg Prod.fst same
      change u = x+(digits.length : Int)-1-(i : Int)+target.val.1 at cols
      simp at bound
      omega
  · intro u v elsewhere
    apply frame
    intro i _ same
    rw [address] at same
    exact elsewhere (congrArg Prod.snd same)

theorem readDigits_eq (board : Board limits) (x y : Int) (digits : List Digit)
    (row : ∀ i : Nat, i < digits.length →
      board.ink (x+(i : Int),y) = digits[i]?.map digitGlyph) :
    readDigits board x y digits.length = some (digitValue digits) := by
  induction digits generalizing x with
  | nil => rfl
  | cons digit rest ih =>
    have first := row 0 (by simp)
    have tail (i : Nat) (inside : i < rest.length) :
        board.ink (x+1+(i : Int),y) = rest[i]?.map digitGlyph := by
      simpa [show x+1+(i : Int) = x+((i+1 : Nat) : Int) by omega] using row (i+1) (by simpa)
    have observed : InkDecimal.read board x y = some (digitGlyph digit) := by
      simpa [InkDecimal.read] using first
    rw [List.length_cons, readDigits, observed]
    simp [guard, bind, Option.bind, pure, digitGlyph, glyph, digit.isLt, ih (x+1) tail, digitValue]

theorem value_zero_iff (digits : List Digit) :
    digitValue digits = 0 ↔ ∀ digit ∈ digits, digit = 0 := by
  induction digits with
  | nil => simp [digitValue]
  | cons d ds ih =>
    simp only [digitValue, List.mem_cons, forall_eq_or_imp]
    have head : d.val = 0 ↔ d = 0 := by
      constructor
      · exact fun h => Fin.ext (by simpa using h)
      · intro h
        simp [h]
    rw [← head, ← ih]
    omega

private theorem glyph_inj {a b : Digit} (same : digitGlyph a = digitGlyph b) : a = b := by
  apply Fin.ext
  exact congrArg (fun glyph : Glyph limits => glyph.val) same

/-- The scan stops at a present nonzero digit, or at the blank beyond a zero row. -/
theorem scanDivisor_runs (board : Board limits) (y : Int) (digits : List Digit)
    (cursor : board.pos = (0,y)) (row : DigitRow board 0 (y-2) digits) :
    ∃ (output : Board limits) (actions : List (Action limits)) (i : Nat), Runs scanDivisor board (output,true) actions ∧
      output.ink = board.ink ∧ output.pos = ((i : Int),y) ∧ i ≤ digits.length ∧
      sees output (.occupied (offset 0 (-2))) = decide (digitValue digits ≠ 0) ∧
      (digitValue digits = 0 → i = digits.length) := by
  obtain ⟨i, leLen, before, endNe⟩ :
      ∃ i : Nat, i ≤ digits.length ∧
        (∀ n < i, digits[n]?.map digitGlyph = some (digitGlyph 0)) ∧
        digits[i]?.map digitGlyph ≠ some (digitGlyph 0) := by
    clear row cursor board y
    induction digits with
    | nil => exact ⟨0, by simp, by omega, by simp⟩
    | cons d ds ih =>
      by_cases zero : d = 0
      · obtain ⟨j, bound, earlier, endNe⟩ := ih
        refine ⟨j+1, by simpa using bound, ?_, endNe⟩
        intro n inside
        cases n with
        | zero => simp [zero]
        | succ n => exact earlier n (by omega)
      · refine ⟨0, by omega, by omega, ?_⟩
        simpa using fun h => zero (glyph_inj h)
  have sampleAt (n : Nat) :
      sample { board with pos := along board.pos east n } (offset 0 (-2)) =
        digits[n]?.map digitGlyph := by
    simpa [sample, along, shift, cursor, Int.sub_eq_add_neg] using row.cell n
  have signs (n : Nat) (within : n ≤ i) :
      sees { board with pos := along board.pos east n } (.isGlyph (offset 0 (-2)) (digitGlyph 0)) =
        decide (n < i) := by
    simp only [sees, sampleAt]
    by_cases lt : n < i
    · simp [lt, before n lt]
    · have equal : n = i := by omega
      subst n
      simp [endNe]
  obtain ⟨out, actions, ran, preserved, pos⟩ :=
    scan_runs (.isGlyph (offset 0 (-2)) (digitGlyph 0)) east board i signs
  have endPos : out.pos = ((i : Int),y) := by simpa [along, shift, cursor] using pos
  have finished : i = digits.length ↔ digitValue digits = 0 := by
    rw [value_zero_iff]
    constructor
    · intro len d member
      obtain ⟨n, inside, equal⟩ := List.mem_iff_getElem.mp member
      have entry := before n (len ▸ inside)
      rw [List.getElem?_eq_getElem inside, equal] at entry
      exact glyph_inj (Option.some.inj entry)
    · intro zero
      by_cases same : i = digits.length
      · exact same
      · have inside : i < digits.length := by omega
        exfalso
        apply endNe
        rw [List.getElem?_eq_getElem inside, zero _ (List.getElem_mem inside)]
        rfl
  refine ⟨out, actions, i, ran, preserved, endPos, leLen, ?_, finished.mpr⟩
  have atCell : sample out (offset 0 (-2)) = digits[i]?.map digitGlyph := by
    simpa [sample, shift, endPos, preserved, Int.sub_eq_add_neg] using row.cell i
  by_cases hz : digitValue digits = 0
  · have atEnd := finished.mpr hz
    simp [sees, atCell, hz, List.getElem?_eq_none (show digits.length ≤ i by omega)]
  · have within : i < digits.length := by
      exact Nat.lt_of_le_of_ne leLen (fun h => hz (finished.mp h))
    simp [sees, atCell, hz, List.getElem?_eq_getElem within]

end Grade4.InkGcd
