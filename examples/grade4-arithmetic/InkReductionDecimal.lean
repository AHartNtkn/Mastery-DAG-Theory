import InkReductionLoader

/-! Write a decimal denominator from the displayed fractional places. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (south walkBy transferRow)
open InkGcd (scan)

private abbrev coefficientPort := offset 0 (-4)
private abbrev denominatorPort := offset 0 (-2)
private abbrev fractionalPort := offset (-4) 4

private def stamp (digit : Digit) : Code limits :=
  .inferAt ⟨denominatorPort, [], by simp, by simp, by decide,
    [(digitGlyph digit, [])], by decide +revert, by simp⟩ .stop

/-- Write a zero for each fractional place, then a one at the first whole place,
then continue with zeros for the remainder of the workspace. -/
def denominatorSweep : Code limits :=
  append (walkBy north 2)
    (.sweep (.occupied fractionalPort) (append (stamp 0) (.move east .stop))
      (append (stamp 1)
        (.move east
          (append (transferRow coefficientPort denominatorPort (by decide) east (fun _ => 0))
            (append (scan (offset (-1) (-4)) west) (walkBy south 2))))))

/-- The displayed fractional width is one or two places. -/
def fractionalWidth : DecimalScale → Nat
  | .tenths => 1
  | .hundredths => 2

/-- Little-endian digits of the displayed coefficient, retaining its fractional
places and one spare high cell. -/
def coefficientDigits (input : DecimalForm) : List Digit :=
  let places := fractionalWidth input.scale
  let whole := (decimalColumns input.whole 0).map Prod.fst
  let fraction := (List.range places).map (fun i => units (input.fractional.val / 10^i))
  fraction ++ whole ++ [0]

/-- Write the raw coefficient digits and mark the fractional places on a separate
guide row. The denominator row starts blank. -/
def decimalDisplay (input : DecimalForm) : Board limits :=
  let places := fractionalWidth input.scale
  let coefficient := coefficientDigits input
  ⟨fun (x,y) =>
    if y = -2 ∧ 0 ≤ x then coefficient[x.toNat]?.map digitGlyph
    else if y = 6 ∧ -4 ≤ x ∧ (x+4).toNat < places then some (digitGlyph 0)
    else none, (0,0)⟩

/-- Load decimal operands through the same loader as fraction operands. -/
def loadDecimal : Code limits := append denominatorSweep load

private theorem stamp_runs (board : Board limits) (digit : Digit)
    (blank : sample board denominatorPort = none) :
    ∃ actions, Runs (stamp digit) board (write board denominatorPort (digitGlyph digit),true) actions := by
  let table : Table limits :=
    ⟨denominatorPort, [], by simp, by simp, by decide, [(digitGlyph digit, [])],
      by decide +revert, by simp⟩

  have filled : fill table board = some (write board denominatorPort (digitGlyph digit)) := by
    simp [fill, table, blank, unanimous, bind, Option.bind, pure, guard, write]
  exact ⟨[.lookup denominatorPort [] (sample (write board denominatorPort (digitGlyph digit)) denominatorPort)],
    ⟨2, [lookup table], by simp [stamp, evaluate, table, filled, bind, Option.bind, pure]⟩⟩

/-- The expected divisor digits have one unit at the first whole place. -/
def scaleDigits (width places : Nat) : List Digit :=
  (List.range width).map (fun i => if i = places then 1 else 0)

private theorem scaleDigits_cell (width places i : Nat) :
    (scaleDigits width places)[i]? = if i < width then some (if i = places then 1 else 0) else none := by
  by_cases inside : i < width
  · simp [scaleDigits, inside]
  · simp [scaleDigits, inside]

/-- Physical place counting produces exactly the divisor row consumed by reduction. -/
theorem denominatorSweep_on_worksheet (input : DecimalForm) (original : Board limits)
    (cursor : original.pos = (0,0))
    (worksheet : ∀ u v : Int, v ≤ 4 ∨ v = 6 ∨ 0 ≤ u →
      original.ink (u,v) = (decimalDisplay input).ink (u,v)) :
    ∃ output actions, Runs denominatorSweep original (output,true) actions ∧
      Operands output 0 ((coefficientDigits input).zip
        (scaleDigits (coefficientDigits input).length (fractionalWidth input.scale))) ∧
      (∀ u v : Int, 0 ≤ u → 4 < v → v ≤ 19 → output.ink (u,v) = none) := by
  let ds := coefficientDigits input
  let e := fractionalWidth input.scale
  let width := ds.length
  have eBound : e < width := by simp [e, width, ds, coefficientDigits]
  have numerator : InkGcd.DigitRow original 0 (-2) ds := by
    intro u
    change original.ink (u,-2) = _
    rw [worksheet u (-2) (.inl (by decide))]
    by_cases sign : 0 ≤ u <;> simp [decimalDisplay, ds, sign]
  have initiallyBlank (u : Int) : original.ink (u,0) = none := by
    rw [worksheet u 0 (.inl (by decide))]
    simp [decimalDisplay]
  let inv (n : Nat) (b : Board limits) : Prop :=
    b.pos = ((n : Int),2) ∧ ∀ u v, b.ink (u,v) =
      if v = 0 ∧ 0 ≤ u ∧ u < (n : Int) then some (digitGlyph 0) else original.ink (u,v)
  obtain ⟨start, steps, startRun, startInk, startPos⟩ := InkDivide.walkBy_runs north 2 original
  have initial : inv 0 start := by
    refine ⟨by simp [startPos, shift, cursor], ?_⟩
    intro u v
    rw [startInk, ite_eq_right (by omega)]
  have detects (i : Nat) (b : Board limits) (state : inv i b) :
      sees b (.occupied fractionalPort) = decide (i < e) := by
    change (b.ink (shift b.pos (-4,4))).isSome = _
    rw [state.1]
    have xAddr : shift ((i : Int),2) (-4,4) = ((i : Int)-4,6) := by simp [shift]; omega
    rw [xAddr,state.2]
    simp [worksheet _ 6 (.inr (.inl rfl)), decimalDisplay,show -4 ≤ (i : Int)-4 by omega,show (i : Int)-4+4=i by omega,e]
    split <;> simp_all
  have stampOnce (i : Nat) (b : Board limits) (state : inv i b) (digit : Digit) :
      ∃ next actions, Runs (append (stamp digit) (.move east .stop)) b (next,true) actions ∧
        next.pos = (((i+1 : Nat) : Int),2) ∧
        ∀ u v, next.ink (u,v) =
          if (u,v) = ((i : Int),0) then some (digitGlyph digit) else b.ink (u,v) := by
    have vacant : sample b denominatorPort = none := by
      simp [sample, shift, state.1, state.2, initiallyBlank]
    let written := write b denominatorPort (digitGlyph digit)
    obtain ⟨next, tail, moved, ink, pos⟩ := InkDivide.walkBy_runs east 1 written
    obtain ⟨actions, ran⟩ := runs_then (stamp_runs b digit vacant) ⟨tail,moved⟩
    refine ⟨next, actions, ran, by simp [pos, written, write, state.1, shift] <;> omega, ?_⟩
    intro u v
    simp [ink, written, write, shift, state.1]
  have step (i : Nat) (lt : i < e) (b : Board limits) (state : inv i b) :
      sees b (.occupied fractionalPort) = true ∧
      ∃ out actions, Runs (append (stamp 0) (.move east .stop)) b (out,true) actions ∧ inv (i+1) out := by
    obtain ⟨out, acts, ran, pos, wrote⟩ := stampOnce i b state 0
    refine ⟨by simp [detects i b state, lt], out, acts, ran, pos, ?_⟩
    intro u v
    rw [wrote, state.2]
    simp only [Prod.mk.injEq]
    split <;> split <;> (first | rfl | omega | (split <;> first | rfl | omega))
  obtain ⟨point, a, stamped, ready⟩ :=
    sweep_runs (.occupied fractionalPort) (append (stamp 0) (.move east .stop)) inv e step
      (fun b h => by simp [detects e b h]) start initial
  obtain ⟨rest, b, one, restPos, marked⟩ := stampOnce e point ready 1
  have markedHead (u v : Int) : rest.ink (u,v) =
      if (u,v) = ((e : Int),0) then some (digitGlyph 1)
      else if v = 0 ∧ 0 ≤ u ∧ u < (e : Int) then some (digitGlyph 0) else original.ink (u,v) := by
    rw [marked, ready.2]
  let tail := ds.drop (e+1)
  have readTail (i : Nat) :
      rest.ink (shift (InkDivide.along rest.pos east i) coefficientPort.val) =
        tail[i]?.map digitGlyph := by
    have atSource : shift (InkDivide.along rest.pos east i) coefficientPort.val =
        (((e+1+i : Nat) : Int),-2) := by simp [InkDivide.along, shift, restPos] <;> omega
    rw [atSource, markedHead]
    simpa [tail, List.getElem?_drop] using numerator.cell (e+1+i)
  have freshTail (i : Nat) (_ : i < tail.length) :
      rest.ink (shift (InkDivide.along rest.pos east i) denominatorPort.val) = none := by
    simp [InkDivide.along, shift, restPos, markedHead, initiallyBlank,
      show (e : Int)+1+(i : Int) ≠ e by omega, show ¬ (e : Int)+1+(i : Int) < e by omega]
  obtain ⟨edge, c, copied, edgePos, written, frame⟩ :=
    InkDivide.transferRow_runs coefficientPort denominatorPort (by decide) east rfl (by decide)
      (fun _ => 0) rest tail readTail freshTail
  have addrs (i : Nat) :
      shift (InkDivide.along rest.pos east i) denominatorPort.val = (((e+1+i : Nat) : Int),0) := by
    simp [InkDivide.along, restPos, shift] <;> omega
  have other (u v : Int) (outside : v ≠ 0 ∨ u < (e+1 : Nat) ∨ (width : Int) ≤ u) :
      edge.ink (u,v) = rest.ink (u,v) := by
    apply frame
    intro i inside h
    rw [addrs] at h
    have ⟨hu,hv⟩ := Prod.mk.inj h
    have len : tail.length = width-(e+1) := List.length_drop ..
    omega
  have atEdge : edge.pos = ((width : Int),2) := by
    simp [edgePos, InkDivide.along, shift, restPos, tail, width] <;> omega
  have edgeNumerator : InkGcd.DigitRow edge 0 (-2) ds :=
    numerator.congr (fun u => by rw [other _ _ (.inl (by omega)), markedHead]; simp)
  obtain ⟨head, d, rewound, headInk, headPos⟩ :=
    InkGcd.rewind_row_runs edge 0 2 (-4) ds (offset (-1) (-4)) rfl width
      (Nat.le_refl _) (by simpa using atEdge) edgeNumerator
  obtain ⟨output, f, lowered, outInk, outPos⟩ := InkDivide.walkBy_runs south 2 head
  have stable := outInk.trans headInk
  have joined := runs_then ⟨steps,startRun⟩ (runs_then ⟨a,stamped⟩
    (runs_then ⟨b,one⟩ (runs_then ⟨c,copied⟩ (runs_then ⟨d,rewound⟩ ⟨f,lowered⟩))))
  obtain ⟨actions, ran⟩ := joined
  let divisor := scaleDigits width e
  have sameWidth : divisor.length = ds.length := by simp [divisor,scaleDigits,width]
  have projections : ((ds.zip divisor).map Prod.fst = ds) ∧ ((ds.zip divisor).map Prod.snd = divisor) := by
    simp [List.map_fst_zip, List.map_snd_zip, sameWidth]
  refine ⟨output, actions, ran, ⟨by simpa [headPos, shift] using outPos, ?_, ?_, ?_⟩, ?_⟩
  · change InkGcd.DigitRow output 0 (-2) ((ds.zip divisor).map Prod.fst)
    rw [projections.1]
    exact edgeNumerator.congr (fun _ => congrFun stable _)
  · change InkGcd.DigitRow output 0 0 ((ds.zip divisor).map Prod.snd)
    rw [projections.2]
    intro u
    rw [stable]
    by_cases sign : 0 ≤ u
    · rw [ite_eq_left sign, Int.sub_zero]
      have address : ((u.toNat : Nat) : Int) = u := by omega
      rw [show divisor[u.toNat]? = _ from scaleDigits_cell width e u.toNat]
      by_cases before : u < (e+1 : Nat)
      · rw [other _ _ (.inr (.inl before)), markedHead]
        have within : u.toNat < width := by omega
        by_cases atPoint : u = e
        · simp [atPoint, eBound]
        · have neq : u.toNat ≠ e := by omega
          have less : u < e := by omega
          simp [within, neq, atPoint, sign, less]
      · by_cases inside : u < width
        · let i := (u-(e+1 : Nat)).toNat
          have bound : i < tail.length := by simp [i, tail, width] at *; omega
          have loc : (u,0) = (((e+1+i : Nat) : Int),0) := by congr 1; dsimp [i]; omega
          have actual := written i bound
          rw [addrs, show ((e+1+i : Nat) : Int) = u from (congrArg Prod.fst loc).symm] at actual
          rw [actual, List.getElem?_eq_getElem bound]
          simp [show u.toNat < width by omega, show u.toNat ≠ e by omega]
        · rw [other _ _ (.inr (.inr (by omega))), markedHead]
          simp [initiallyBlank, show ¬ u.toNat < width by omega, show u ≠ e by omega, show ¬ u < e by omega]
    · rw [ite_eq_right sign, other _ _ (.inr (.inl (by omega))), markedHead]
      simp [initiallyBlank, show u ≠ e by omega, sign]
  · intro u v below high low
    rw [stable, other _ _ (.inl (by omega)), markedHead]
    simp [worksheet u v (.inl below), decimalDisplay, show v ≠ 0 by omega, show v ≠ -2 by omega, show v ≠ 6 by omega]
  · intro u v nonnegative high below
    rw [stable, other _ _ (.inl (by omega)), markedHead]
    have placeBound : fractionalWidth input.scale ≤ 2 := by cases input.scale <;> decide
    simp [worksheet u v (.inr (.inr nonnegative)), decimalDisplay,show v ≠ 0 by omega,show v ≠ -2 by omega,
      show ¬ (u+4).toNat < fractionalWidth input.scale by omega]

theorem denominatorSweep_runs (input : DecimalForm) :
    ∃ output actions, Runs denominatorSweep (decimalDisplay input) (output,true) actions ∧
      Operands output 0 ((coefficientDigits input).zip
        (scaleDigits (coefficientDigits input).length (fractionalWidth input.scale))) ∧
      (∀ u v : Int, 0 ≤ u → 4 < v → v ≤ 19 → output.ink (u,v) = none) :=
  denominatorSweep_on_worksheet input _ rfl (fun _ _ _ => rfl)

private theorem digitValue_append (front rest : List Digit) :
    digitValue (front ++ rest) = digitValue front + 10 ^ front.length * digitValue rest := by
  induction front with
  | nil => simp [digitValue]
  | cons d ds ih =>
    simp [digitValue, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

theorem scaleDigits_value (width places : Nat) (fits : places < width) :
    digitValue (scaleDigits width places) = 10^places := by
  induction width generalizing places with
  | zero => omega
  | succ width ih =>
    rw [scaleDigits, List.range_succ_eq_map, List.map_cons, digitValue, List.map_map]
    cases places with
    | zero =>
      have zeros (xs : List Nat) : digitValue (xs.map (fun _ => (0 : Digit))) = 0 := by
        induction xs with
        | nil => rfl
        | cons _ _ ih => simp [digitValue, ih]
      simp [Function.comp_def, zeros]
    | succ places =>
      have inside : places < width := by omega
      have mapped :
          (List.range width).map ((fun i => if i = places+1 then (1 : Digit) else 0) ∘ Nat.succ) =
            scaleDigits width places := by
        simp [scaleDigits, Function.comp_def]
      rw [mapped, ih places inside]
      simp [Nat.pow_succ, Nat.mul_comm]

/-- The raw coefficient digits are the decimal's value at its displayed scale. -/
theorem coefficientDigits_value (input : DecimalForm) :
    digitValue (coefficientDigits input) = input.numerator := by
  have whole := (decimalColumns_values input.whole 0).1
  rw [InkDivide.inputValue_map] at whole
  cases input with
  | mk wholePart scale fractional =>
    cases scale with
    | tenths =>
      have bound : fractional.val < 10 := fractional.isLt
      simp [coefficientDigits, fractionalWidth, digitValue_append, digitValue, units,
        DecimalForm.numerator, DecimalScale.value, List.range_succ, whole, Nat.mod_eq_of_lt bound]
      omega
    | hundredths =>
      have bound : fractional.val < 100 := fractional.isLt
      have small : fractional.val / 10 < 10 := by omega
      have split := Nat.mod_add_div fractional.val 10
      simp [coefficientDigits, fractionalWidth, digitValue_append, digitValue, units,
        DecimalForm.numerator, DecimalScale.value, List.range_succ, whole, Nat.mod_eq_of_lt small]
      omega

end Grade4.InkReduction
