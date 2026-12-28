import InkCompare
import InkStandingClearanceBounds

/-! A printed decimal comparison normalizes alignments before comparing digits. -/

set_option autoImplicit false

namespace Grade4.InkCompareDecimal
open Ink Ink.Procedure Ink.Preparation Grade4.InkDecimal Grade4.InkBand

abbrev Printed := Fin 11
abbrev PrintedColumns := List (Printed × Printed)
def printDigit (d : Digit) : Printed := ⟨d.val, by omega⟩
private def align (d : Printed) : Digit := if h : d.val < 10 then ⟨d.val,h⟩ else 0
abbrev inkDigit (d : Printed) : Glyph limits := glyph (by decide) d

def hundredths (d : DecimalForm) : Printed :=
  match d.scale with
  | .tenths => 10
  | .hundredths => printDigit (units d.fractional.val)

def tenths (d : DecimalForm) : Printed :=
  printDigit (units (match d.scale with
    | .tenths => d.fractional.val
    | .hundredths => d.fractional.val / 10))

def printed (input : DecimalForm × DecimalForm) : PrintedColumns :=
  (hundredths input.1, hundredths input.2) :: (tenths input.1, tenths input.2) ::
    (decimalColumns input.1.whole input.2.whole).map (fun p => (printDigit p.1, printDigit p.2))

private abbrev rawLeft := offset 0 (-3)
private abbrev rawRight := offset 0 (-4)
private abbrev leftTarget := offset 0 2
private abbrev rightTarget := offset 0 0
private abbrev hasRaw : Sensor limits := .occupied rawLeft
private abbrev previous : Sensor limits := .occupied (offset (-1) (-3))

private def leftTable : Recollection limits :=
  ⟨leftTarget, [rawLeft], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) align, by decide⟩

private def rightTable : Recollection limits :=
  ⟨rightTarget, [rawRight], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) align, by decide⟩

private def normalize : Code limits := .inferAt leftTable (.inferAt rightTable (.move east .stop))
private def prepareRows : Code limits :=
  append (.sweep hasRaw normalize .stop)
    (.sweep previous (.move west .stop) (.move north (.move north .stop)))

def program : Code limits := append prepareRows InkCompare.program
def readout := InkCompare.readout

def canvas (cols : PrintedColumns) (written : Nat) (cursor : Site) : Board limits :=
  ⟨fun (x,y) => if x < 0 then none else
    if y = -5 then cols[x.toNat]?.map (inkDigit ∘ Prod.fst) else
    if y = -6 then cols[x.toNat]?.map (inkDigit ∘ Prod.snd) else
    if y = -7 ∧ x = 2 then some 19 else
    if y = -8 ∧ x = 2 then some 19 else
    if y = 5 ∧ x.toNat = cols.length then some 19 else
    if x.toNat < written ∧ y = 0 then cols[x.toNat]?.map (digitGlyph ∘ align ∘ Prod.fst) else
    if x.toNat < written ∧ y = -2 then cols[x.toNat]?.map (digitGlyph ∘ align ∘ Prod.snd) else none,
    cursor⟩

/-- The hundredths cell holds blank-place glyph 10 when the number displays only tenths. -/
def display (input : DecimalForm × DecimalForm) : Board limits := canvas (printed input) 0 (0,-2)

private theorem normalization_step (cols : PrintedColumns) (i : Nat) (hi : i < cols.length) :
    ∃ actions, Runs normalize (canvas cols i (i,-2))
      (canvas cols (i+1) (((i+1 : Nat) : Int),-2),true) actions := by
  let input := canvas cols i (i,-2)
  let left := write input leftTarget (digitGlyph (align cols[i].1))
  let right := write left rightTarget (digitGlyph (align cols[i].2))
  have fillLeft : fill leftTable input = some left := by
    apply unary_fill (apply := align) rfl
    · simp [input, canvas, sample, shift, leftTable]
    · change (do let d ← sample input rawLeft; some [d]) = _
      have found : sample input rawLeft = some (inkDigit cols[i].1) := by
        simp [input, canvas, sample, shift, List.getElem?_eq_getElem hi, Function.comp_def,
          show ¬(i : Int) < 0 by omega]
      rw [found]
      rfl
  have fillRight : fill rightTable left = some right := by
    apply unary_fill (apply := align) rfl
    · simp [left, input, write, canvas, sample, shift, rightTable]
    · change (do let d ← sample left rawRight; some [d]) = _
      have found : sample left rawRight = some (inkDigit cols[i].2) := by
        simp [left, input, write, canvas, sample, shift, List.getElem?_eq_getElem hi, Function.comp_def,
          show ¬(i : Int) < 0 by omega]
      rw [found]
      rfl
  have effect : moveBy east right = canvas cols (i+1) (((i+1 : Nat) : Int),-2) := by
    have sameInk : (moveBy east right).ink = (canvas cols (i+1) (((i+1 : Nat) : Int),-2)).ink := by
      funext (x,y)
      have range : x.toNat < i+1 ↔ x.toNat < i ∨ x.toNat = i := by omega
      have same : 0 ≤ x → (x.toNat = i ↔ x = (i : Int)) := by omega
      by_cases neg : x < 0
      · have other : x ≠ (i : Int) := by omega
        simp [right, left, input, canvas, moveBy, write, shift, neg, other]
      · by_cases sameX : x = (i : Int)
        · subst x
          simp [right, left, input, canvas, moveBy, write, shift, neg, hi,
            Function.comp_def]
          grind
        · have sameWidth : x.toNat < i+1 ↔ x.toNat < i := by
            rw [range, same (by omega)]
            simp [sameX]
          have sameBound : x < (i : Int) + 1 ↔ x.toNat < i := by omega
          simp [right, left, input, canvas, moveBy, write, shift, neg, sameX, sameBound]
    have samePos : (moveBy east right).pos = (canvas cols (i+1) (((i+1 : Nat) : Int),-2)).pos := by
      simp [right, left, input, canvas, moveBy, write, shift]
    exact (congrArg (fun f => Board.mk f (moveBy east right).pos) sameInk).trans
      (congrArg (Board.mk (canvas cols (i+1) (((i+1 : Nat) : Int),-2)).ink) samePos)
  refine ⟨[.lookup leftTarget [rawLeft] (sample left leftTarget), .lookup rightTarget [rawRight]
      (sample right rightTarget), .move east], ⟨4, [lookup leftTable, lookup rightTable, walk], ?_⟩⟩
  change evaluate 4 normalize input = _
  simp only [normalize, evaluate, fillLeft, fillRight, bind, Option.bind, pure]
  change some ((moveBy east right,true),_,_) = _
  rw [effect]
  rfl


private theorem prepare_runs (cols : PrintedColumns) :
    ∃ actions, Runs prepareRows (canvas cols 0 (0,-2))
      (canvas cols cols.length (0,0),true) actions := by
  let forward (i : Nat) (board : Board limits) := board = canvas cols i (i,-2)
  have sensed (i : Nat) (hi : i < cols.length) :
      sees (canvas cols i (i,-2)) hasRaw = true := by
    simp [sees, sample, shift, canvas, List.getElem?_eq_getElem hi, show ¬(i : Int) < 0 by omega]
  have halted : sees (canvas cols cols.length (cols.length,-2)) hasRaw = false := by
    simp [sees, sample, shift, canvas, show ¬(cols.length : Int) < 0 by omega]
  obtain ⟨last, front, ran, finish⟩ := InkBand.sweep_runs hasRaw normalize forward cols.length
    (fun i hi board valid => by
      change board = _ at valid
      subst board
      obtain ⟨acts, stepped⟩ := normalization_step cols i hi
      exact ⟨sensed i hi, _, acts, stepped, rfl⟩)
    (fun board valid => by rw [show board = _ from valid]; exact halted)
    _ rfl
  change last = _ at finish
  subst last
  let backward (i : Nat) (board : Board limits) :=
    board = canvas cols cols.length ((cols.length : Int) - i,-2)
  have back (i : Nat) (hi : i < cols.length) :
      sees (canvas cols cols.length ((cols.length : Int)-i,-2)) previous = true := by
    let j := cols.length-i-1
    have atCell : (cols.length : Int) - (i : Int) + -1 = (j : Int) := by dsimp [j]; omega
    have inside : j < cols.length := by dsimp [j]; omega
    simp [sees, sample, shift, canvas, atCell, List.getElem?_eq_getElem inside,
      show ¬(j : Int) < 0 by omega]
  obtain ⟨first, retreat, rewound, positioned⟩ :=
    InkBand.sweep_runs previous (.move west .stop) backward cols.length
      (fun i hi board valid => by
        change board = _ at valid
        subst board
        refine ⟨back i hi, _, [.move west], ⟨2, [walk], rfl⟩, ?_⟩
        simp [backward, shift, canvas]
        omega)
      (fun board valid => by
        change board = _ at valid
        rw [valid]
        simp [sees, sample, shift, canvas])
      (canvas cols cols.length (cols.length,-2)) (by simp [backward])
  have atStart : first = canvas cols cols.length (0,-2) := by simpa [backward] using positioned
  rw [atStart] at rewound
  have up : Runs (.move north (.move north .stop)) (canvas cols cols.length (0,-2))
      (canvas cols cols.length (0,0),true) [.move north,.move north] := ⟨3,[walk,walk],rfl⟩
  obtain ⟨returnActions, returned⟩ := runs_then ⟨retreat, rewound⟩ ⟨_,up⟩
  exact runs_then ⟨front, ran⟩ ⟨returnActions, returned⟩


private def aligned (cols : PrintedColumns) : Columns :=
  cols.map fun p => (align p.1, align p.2)

private theorem ready (cols : PrintedColumns) :
    InkSubtract.Unseeded (canvas cols cols.length (0,0)) 0 (aligned cols) := by
  refine ⟨by simp [InkDecimal.read, canvas], rfl, ?_, ?_, by simp [InkDecimal.read, write, canvas, shift], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases inside : i < cols.length
    · simp [InkDecimal.read, write, shift, canvas, aligned,
        inside, Function.comp_def, show ¬(i : Int) < 0 by omega]
    · simp [InkDecimal.read, write, shift, canvas, aligned,
        inside, show ¬(i : Int) < 0 by omega]
  · intro i
    by_cases inside : i < cols.length
    · simp [InkDecimal.read, write, shift, canvas, aligned,
        inside, Function.comp_def, show ¬(i : Int) < 0 by omega]
    · simp [InkDecimal.read, write, shift, canvas, aligned,
        inside, show ¬(i : Int) < 0 by omega]
  · intro i
    simp [InkDecimal.read, write, shift, canvas, show (i : Int)+1 ≠ 0 by omega]
  all_goals intro i; simp [InkDecimal.read, write, shift, canvas]

private theorem align_digit (d : Digit) : align (printDigit d) = d := by
  apply Fin.ext
  simp [align, printDigit, d.isLt]

private theorem forward_value (input : DecimalForm × DecimalForm) :
    inputValue Prod.fst (aligned (printed input)) =
      input.1.numerator * (100 / input.1.scale.value) ∧
    inputValue Prod.snd (aligned (printed input)) =
      input.2.numerator * (100 / input.2.scale.value) := by
  have sameRow (cols : Columns) :
      aligned (cols.map fun p => (printDigit p.1, printDigit p.2)) = cols := by
    induction cols with
    | nil => rfl
    | cons head tail ih =>
      change (align (printDigit head.1), align (printDigit head.2)) ::
        aligned (tail.map fun p => (printDigit p.1, printDigit p.2)) = _
      rw [ih, align_digit, align_digit]
  have unpack :
      aligned (printed input) = (align (hundredths input.1), align (hundredths input.2)) ::
        (align (tenths input.1), align (tenths input.2)) :: decimalColumns input.1.whole input.2.whole := by
    change _ :: _ :: aligned _ = _
    rw [sameRow]
  rw [unpack]
  obtain ⟨left, right⟩ := decimalColumns_values input.1.whole input.2.whole
  obtain ⟨⟨lw, ls, lf⟩, ⟨rw, rs, rf⟩⟩ := input
  constructor
  · cases ls <;> simp [inputValue, left, hundredths, tenths, align_digit, DecimalForm.numerator,
      DecimalScale.value, units, show align 10 = 0 by decide] <;>
      have bound := lf.isLt <;> simp [DecimalScale.value] at bound <;> omega
  · cases rs <;> simp [inputValue, right, hundredths, tenths, align_digit, DecimalForm.numerator,
      DecimalScale.value, units, show align 10 = 0 by decide] <;>
      have bound := rf.isLt <;> simp [DecimalScale.value] at bound <;> omega

private theorem compare_rescaled (input : DecimalForm × DecimalForm) :
    compareDecimalCorrect input (compare
      (input.1.numerator * (100 / input.1.scale.value))
      (input.2.numerator * (100 / input.2.scale.value))) := by
  obtain ⟨⟨lw, ls, lf⟩, ⟨rw, rs, rf⟩⟩ := input
  cases ls <;> cases rs <;>
    simp only [compareDecimalCorrect, DecimalScale.value] <;>
    generalize ({ whole := lw, scale := _, fractional := lf } : DecimalForm).numerator = a <;>
    generalize ({ whole := rw, scale := _, fractional := rf } : DecimalForm).numerator = b <;>
    simp only [show 100 / (10 : Nat) = 10 by decide, show 100 / (100 : Nat) = 1 by decide,
      Nat.mul_one, compareCorrect] <;>
    split
  all_goals rename_i h
  all_goals first
    | have lt := Nat.compare_eq_lt.mp h; omega
    | have eq := Nat.compare_eq_eq.mp h; omega
    | have gt := Nat.compare_eq_gt.mp h; omega

/-- The normalization rows and the comparison's working columns form its workspace. -/
def workspace (p : Site) : Prop := 0 ≤ p.1 ∨ p.2 ≤ 0

instance : DecidablePred workspace := fun p => inferInstanceAs (Decidable (0 ≤ p.1 ∨ p.2 ≤ 0))

theorem solves_compareDecimal_with_margin (input : DecimalForm × DecimalForm)
    (original : Board limits) (cursor : original.pos = (0,-2))
    (agrees : ∀ p, workspace p → original.ink p = (display input).ink p) :
    ∃ output actions answer, Runs program original (output,true) actions ∧
      readout output = some answer ∧ compareDecimalCorrect input answer ∧
      InkDecimal.read output (-1) (-3) = none := by
  let cols := printed input
  let normalized := canvas cols cols.length (0,0)
  let pulled := overlay workspace normalized original
  obtain ⟨prepActions, prepared⟩ := prepare_runs cols
  have normalizedRun : Runs prepareRows (display input) (normalized,true) prepActions := prepared
  have bounds : verticalBounds prepareRows = some (2,2) := by decide +kernel
  have within : confines workspace (display input).pos prepActions := by
    apply confines_mono (source := fun p => p.2 ≤ (display input).pos.2 + 2) _ (confines_below bounds normalizedRun)
    intro p low
    right
    simpa [display, canvas] using low
  have originalOverlay : overlay workspace (display input) original = original := by
    apply (Board.mk.injEq ..).mpr
    refine ⟨funext ?_, cursor.symm⟩
    intro p
    by_cases inside : workspace p
    · simp [overlay, inside, agrees p inside]
    · simp [overlay, inside]
  have preparedOriginal := replayConfined workspace original normalizedRun within
  rw [originalOverlay] at preparedOriginal
  have localInk (u v : Int) (inside : workspace (u,v)) :
      InkDecimal.read pulled u v = InkDecimal.read normalized u v := by
    simp [InkDecimal.read, pulled, overlay, inside]
  have readyOriginal : InkSubtract.Unseeded pulled 0 (aligned cols) :=
    (ready cols).on_worksheet rfl (fun u v east => localInk u v (.inl east))
  obtain ⟨output, compareActions, ran, result, margin⟩ :=
    InkCompare.compare_rows_margin (aligned cols) pulled readyOriginal
      (fun z neg => (localInk z (-1) (.inr (by omega))).trans (by simp [normalized, InkDecimal.read, canvas, neg]))
      (fun z => (localInk z (-3) (.inr (by omega))).trans (by simp [normalized, InkDecimal.read, canvas]))
  obtain ⟨actions, complete⟩ := runs_then ⟨prepActions, preparedOriginal⟩ ⟨compareActions, ran⟩
  obtain ⟨left, right⟩ := forward_value input
  refine ⟨output, actions, _, complete, result, ?_, margin⟩
  change compareDecimalCorrect input (compare (inputValue Prod.fst (aligned (printed input)))
    (inputValue Prod.snd (aligned (printed input))))
  rw [left, right]
  exact compare_rescaled input

theorem solves_compareDecimal_on_worksheet (input : DecimalForm × DecimalForm)
    (original : Board limits) (cursor : original.pos = (0,-2))
    (agrees : ∀ p, workspace p → original.ink p = (display input).ink p) :
    ∃ output actions answer, Runs program original (output,true) actions ∧
      readout output = some answer ∧ compareDecimalCorrect input answer := by
  obtain ⟨output, actions, answer, ran, read, correct, _⟩ := solves_compareDecimal_with_margin input original cursor agrees
  exact ⟨output, actions, answer, ran, read, correct⟩

theorem solves_compareDecimal (input : DecimalForm × DecimalForm) :
    ∃ output actions answer, Runs program (display input) (output,true) actions ∧
      readout output = some answer ∧ compareDecimalCorrect input answer := by
  exact solves_compareDecimal_on_worksheet input (display input) rfl (fun _ _ => rfl)

open SkillModel

private def ReturnHead (scope : Board limits → Prop) (board : Board limits) : Prop :=
  SweepHead (fun b => SweepHead scope hasRaw normalize b ∧ sees b hasRaw = false)
    previous (.move west .stop) board ∧ sees board previous = false

private theorem return_invoked : ∃ board, ReturnHead (Completed program) board := by
  let zero : DecimalForm := ⟨0,.tenths,⟨0, by decide⟩⟩
  let cols : PrintedColumns := [(10,10),(0,0),(0,0)]
  have printedZero : printed (zero,zero) = cols := by
    unfold printed zero
    rw [decimalColumns]
    rfl
  let origin := canvas cols 0 (0,-2)
  obtain ⟨output, actions, _, ran, _, _⟩ := solves_compareDecimal (zero,zero)
  have entered : Completed program origin := ⟨(output,true), actions, by
    simpa [display, printedZero] using ran⟩
  have first := SweepHead.entry (sensor := hasRaw) (body := normalize) entered
  obtain ⟨_, copied0⟩ := normalization_step cols 0 (by decide)
  obtain ⟨_, copied1⟩ := normalization_step cols 1 (by decide)
  obtain ⟨_, copied2⟩ := normalization_step cols 2 (by decide)
  have after0 := first.advance (by decide) copied0
  have after1 := after0.advance (by decide) copied1
  have after2 := after1.advance (by decide) copied2
  let rewindScope := fun b => SweepHead (Completed program) hasRaw normalize b ∧ sees b hasRaw = false
  have rightEnd : rewindScope (canvas cols 3 (3,-2)) := ⟨after2, by decide⟩
  have back0 := SweepHead.entry (sensor := previous) (body := .move west .stop) rightEnd
  have walkWest (x : Int) :
      Runs (.move west .stop) (canvas cols 3 (x,-2)) (canvas cols 3 (x + -1,-2),true)
        [.move west] := ⟨2,[walk],rfl⟩
  have back1 := back0.advance (by decide) (walkWest 3)
  have back2 := back1.advance (by decide) (walkWest 2)
  have back3 := back2.advance (by decide) (walkWest 1)
  exact ⟨_, back3, by decide⟩

/-- Reuse a mastered whole-number comparison after normalizing the printed digits. -/
theorem comparison_after_whole {mastered : Code limits → Prop}
    (known : Available mastered InkCompare.program) :
    Achievable weights mastered program 74 15 := by
  have reuse : Derives weights mastered (fun board => ∃ mid,
      (∃ first, ReturnHead (Completed program) first ∧ mid = moveBy north first) ∧
      board = moveBy north mid) InkCompare.program 34 4 := by
    apply Derives.reuse (rest := .stop) _ known .stop
    obtain ⟨first, valid⟩ := return_invoked
    exact ⟨_, _, ⟨first, valid, rfl⟩, rfl⟩
  exact ⟨program, Equivalent.refl _, .sweep (.lookup (.lookup (.move .stop)))
    (.sweep (.move .stop) (.move (.move reuse)))⟩

/-- The written columns determine both decimal forms, including their displayed scales. -/
theorem display_injective : Function.Injective display := by
  intro a b equal
  have printedEqual : printed a = printed b := by
    apply List.ext_getElem?
    intro i
    have left := congrArg (fun board : Board limits => board.ink (i, -5)) equal
    have right := congrArg (fun board : Board limits => board.ink (i, -6)) equal
    simp [display, canvas, show ¬ (i : Int) < 0 by omega] at left right
    cases ha : (printed a)[i]? <;> cases hb : (printed b)[i]? <;>
      simp_all [Prod.ext_iff]
    exact ⟨Fin.ext (congrArg (fun g : Glyph limits => g.val) left),
      Fin.ext (congrArg (fun g : Glyph limits => g.val) right)⟩
  have first : hundredths a.1 = hundredths b.1 :=
    congrArg (fun cols : PrintedColumns => (cols.headD (0, 0)).1) printedEqual
  have second : hundredths a.2 = hundredths b.2 :=
    congrArg (fun cols : PrintedColumns => (cols.headD (0, 0)).2) printedEqual
  have decimal_eq (x y : DecimalForm) (p : hundredths x = hundredths y)
      (value : x.numerator * (100 / x.scale.value) = y.numerator * (100 / y.scale.value)) :
      x = y := by
    obtain ⟨xw, xs, xf⟩ := x
    obtain ⟨yw, ys, yf⟩ := y
    have xBound := xf.isLt
    have yBound := yf.isLt
    have place := congrArg (fun d : Printed => d.val) p
    cases xs <;> cases ys <;> simp [hundredths, printDigit, units,
      DecimalForm.numerator, DecimalScale.value] at place value xBound yBound
    all_goals
      first
      | omega
      | have sameWhole : xw = yw := by omega
        have sameFraction : xf = yf := Fin.ext (by omega)
        cases sameWhole; cases sameFraction; rfl
  apply Prod.ext
  · apply decimal_eq a.1 b.1 first
    rw [← (forward_value a).1, ← (forward_value b).1, printedEqual]
  · apply decimal_eq a.2 b.2 second
    rw [← (forward_value a).2, ← (forward_value b).2, printedEqual]

end Grade4.InkCompareDecimal
