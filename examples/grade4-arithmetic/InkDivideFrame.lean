import InkDivideArithmetic
import InkTranslate

/-! Translation of finite Ink runs and the subtraction footprint in a division band. -/

set_option autoImplicit false

namespace Grade4.InkDivide
open Ink Ink.Procedure InkDecimal

/-- Move the coordinate origin vertically, transporting the cursor and all ink. -/
abbrev translate {bound : Limits} (delta : Int) (board : Board bound) : Board bound :=
  InkTranslate.translate 0 delta board

private theorem translate_back {bound : Limits} (delta : Int) (board : Board bound) :
    translate delta (translate (-delta) board) = board := by
  cases board with
  | mk ink pos =>
    simp only [InkTranslate.translate, Board.mk.injEq]
    constructor
    · funext site
      rcases site with ⟨x,y⟩
      simp
    · change (pos.1+0+0, pos.2 + -delta + delta) = pos
      exact Prod.ext (by omega) (by omega)

/-- A generic blank scratch band can be subtracted at any vertical coordinate.
The carry occupies the right edge and the frame covers the whole ambient board. -/
theorem subtraction_band_runs (input : Board limits) (x y : Int) (cols : Columns)
    (ready : InkSubtract.Unseeded (translate (-y) input) x cols) :
    ∃ (output : Board limits) (actions : List (Action limits)) (digits : List Digit) (carry : Carry),
      Runs InkSubtract.program input (output,true) actions ∧
      output.pos = (x + (cols.length : Int), y) ∧ digits.length = cols.length ∧
      (∀ i : Nat, InkDecimal.read output (x+i) (y-1) = digits[i]?.map digitGlyph) ∧
      InkDecimal.read output (x + cols.length) (y+2) = some (carryGlyph carry) ∧
      inputValue Prod.snd cols + InkBand.digitValue digits + 10 ^ cols.length * carry.val =
        inputValue Prod.fst cols + 10 ^ cols.length ∧
      confines (fun site => x ≤ site.1 ∧ site.1 ≤ x+cols.length) input.pos actions ∧
      ∀ u v, (u,v) ≠ (x,y+2) → ¬ InkSubtract.SweepWrites x cols.length u (v-y) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨localOutput, trace, digits, carry, ran, cursor, width, stored, last, equation, frame⟩ :=
    InkSubtract.program_runs cols (translate (-y) input) x ready
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  have localRan : Runs InkSubtract.program (translate (-y) input) (localOutput,true) actions :=
    ⟨_, trace, labelled⟩
  let region : Site → Prop := fun site => x ≤ site.1 ∧ site.1 ≤ x+cols.length
  obtain ⟨checked, checkedActions, checkedRun, localSafe⟩ :=
    InkSubtract.programConfined_runs cols (translate (-y) input) x ready region
      (fun _ _ lo hi _ _ => ⟨lo, hi⟩)
  have equal := (runs_labelled_unique localRan checkedRun).2
  rw [← equal] at localSafe
  have globalRan := InkTranslate.translate_runs_exact 0 y localRan
  rw [show InkTranslate.translate 0 y (translate (-y) input) = input from translate_back y input] at globalRan
  have safe := (confines_shift 0 y region (translate (-y) input).pos actions).mpr
    (show confines (fun p => region (shift p (0,y))) (translate (-y) input).pos actions from
      confines_mono (fun p h => by simpa [region, shift] using h) localSafe)
  have position : shift (translate (-y) input).pos (0,y) = input.pos := by
    have eq := congrArg Board.pos (translate_back y input)
    simpa [InkTranslate.translate, shift] using eq
  rw [position] at safe
  refine ⟨translate y localOutput, actions, digits, carry, globalRan,
    by simp [InkTranslate.translate, cursor], width, ?_, ?_, equation, safe, ?_⟩
  · intro i
    simpa [InkDecimal.read, InkTranslate.translate, show y-1-y = -1 by omega] using stored i
  · simpa [InkDecimal.read, InkTranslate.translate, show y+2-y = 2 by omega] using last
  · intro u v offSeed outside
    have localOff : (u,v-y) ≠ (x,2) := by
      intro hit
      have ⟨hu,hv⟩ := Prod.mk.inj hit
      exact offSeed (Prod.ext hu (by omega))
    have preserved := frame u (v-y) localOff outside
    simpa [InkDecimal.read, InkTranslate.translate] using preserved

/-- The terminal carry test sees whether the trial subtraction succeeded. On success,
the new right-hand track has the exact nonnegative difference. -/
theorem compare_trial (output : Board limits) (x y : Int) (cols : Columns)
    (digits : List Digit) (carry : Carry)
    (cursor : output.pos = (x + (cols.length : Int), y))
    (width : digits.length = cols.length)
    (written : InkDecimal.read output (x + cols.length) (y+2) = some (carryGlyph carry))
    (equation : inputValue Prod.snd cols + InkBand.digitValue digits +
        10 ^ cols.length * carry.val = inputValue Prod.fst cols + 10 ^ cols.length) :
    (sees output (.isGlyph (offset 0 2) (carryGlyph 1)) = true ↔
      inputValue Prod.snd cols ≤ inputValue Prod.fst cols) ∧
    (sees output (.isGlyph (offset 0 2) (carryGlyph 1)) = true →
      InkBand.digitValue digits = inputValue Prod.fst cols - inputValue Prod.snd cols) := by
  have sampleCarry : sample output (offset 0 2) = some (carryGlyph carry) := by
    simpa [sample, shift, cursor, InkDecimal.read] using written
  have testCarry : sees output (.isGlyph (offset 0 2) (carryGlyph 1)) = true ↔ carry = 1 := by
    simp [sees, sampleCarry, glyph, Fin.ext_iff]
  have bound := InkSubtract.digitValue_lt digits
  rw [width] at bound
  rw [testCarry]
  exact trial_carry_correct _ _ _ _ _ bound equation


/-- The division-band scratch region satisfies the ordinary subtraction entry conditions. -/
theorem Band.subtraction_ready {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool}
    (ready : Band board y columns digits quotient enabled) :
    InkSubtract.Unseeded (translate (-y) board) 0 columns := by
  let localBoard := translate (-y) board
  let seeded := write localBoard (offset 0 2) (carryGlyph 1)
  have zero : localBoard.pos = (0,0) := by simp [localBoard, InkTranslate.translate, ready.cursor] <;> omega
  have translated (u v : Int) : InkDecimal.read localBoard u v =
      InkDecimal.read board u (y+v) := by
    simp [localBoard, InkTranslate.translate, InkDecimal.read, Int.add_comm]
  have seed (u v : Int) : InkDecimal.read seeded u v =
      if (u,v) = (0,2) then some (carryGlyph 1) else InkDecimal.read board u (y+v) := by
    change (if (u,v) = shift localBoard.pos (0,2) then some (carryGlyph 1)
      else InkDecimal.read localBoard u v) = _
    rw [zero, translated u v]
    rfl
  have scratch (u v : Int) (h : 0 ≤ u) (bound : v ≤ 4)
      (rem : v ≠ 0) (div : v ≠ -2) : InkDecimal.read board u (y+v) = none :=
    ready.blank _ _ (by omega) (by unfold BandSlots; omega)
  change InkDecimal.read localBoard 0 2 = none ∧ InkSubtract.Ready seeded 0 columns 1
  refine ⟨?_, zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [translated, scratch _ _ (by decide) (by decide) (by decide) (by decide)]
  · intro i
    rw [seed]
    simpa [Function.comp_def] using ready.remainder i
  · intro i
    rw [seed]
    simpa [Function.comp_def, Int.sub_eq_add_neg] using ready.divisor i
  · rw [seed, ite_eq_left rfl]
  · intro i
    have off : ((0 : Int)+((i+1 : Nat) : Int), (2 : Int)) ≠ (0,2) := by
      intro eq
      have first := congrArg Prod.fst eq
      simp at first
      omega
    rw [seed, ite_eq_right off, scratch _ _ (by omega) (by decide) (by decide) (by decide)]
  · intro i
    rw [seed, ite_eq_right (by simp), scratch _ _ (by omega) (by decide) (by decide) (by decide)]
  · intro i
    rw [seed, ite_eq_right (by simp), scratch _ _ (by omega) (by decide) (by decide) (by decide)]
  · intro i
    rw [seed, ite_eq_right (by simp), scratch _ _ (by omega) (by decide) (by decide) (by decide)]
  · intro i
    rw [seed, ite_eq_right (by simp), scratch _ _ (by omega) (by decide) (by decide) (by decide)]

private theorem zip_projections (columns : Columns) (digits : List Digit)
    (width : digits.length = columns.length) :
    ((digits.zip (columns.map Prod.snd)).map Prod.fst = digits) ∧
      ((digits.zip (columns.map Prod.snd)).map Prod.snd = columns.map Prod.snd) := by
  induction columns generalizing digits with
  | nil => simp_all
  | cons head tail ih =>
    cases digits with
    | nil => simp at width
    | cons digit rest =>
      obtain ⟨left, right⟩ := ih rest (by simpa using width)
      simp [left, right]

theorem inputValue_map (get : Digit × Digit → Digit) (cols : Columns) :
    inputValue get cols = InkBand.digitValue (cols.map get) := by
  induction cols with
  | nil => rfl
  | cons head tail ih => simp [inputValue, InkBand.digitValue, ih]

/-- Cells above a band's scratch space, and the old left margin down to its
divisor row, are preserved by subsequent division work. -/
structure UpperFrame (input output : Board limits) (y : Int) : Prop where
  above : ∀ u v, y+4 < v ∨ (u < 0 ∧ y-2 ≤ v) → InkDecimal.read output u v = InkDecimal.read input u v
  margin : HighMargin input output

private theorem UpperFrame.trans {input middle output : Board limits} {top next : Int}
    (above : next ≤ top) (first : UpperFrame input middle top) (second : UpperFrame middle output next) :
    UpperFrame input output top := by
  refine ⟨?_, first.margin.trans second.margin⟩
  intro u v allowed
  rw [second.above _ _ (by omega), first.above _ _ allowed]

/-- One real trial retains both operands when subtraction fails. A successful trial
writes the exact difference and increments the quotient digit. -/
theorem division_trial_frame_runs (input : Board limits) (y : Int) (cols : Columns)
    (remaining higher : List Digit) (digit : Digit)
    (ready : Band input y cols remaining (digit :: higher) true) :
    ∃ (output : Board limits) (actions : List (Action limits)) (next : Columns) (success : Bool),
      Runs trial input (output,true) actions ∧
      Band output (y-7) next remaining (trialDigit success digit :: higher) success ∧
      next.length = cols.length ∧ inputValue Prod.snd next = inputValue Prod.snd cols ∧
      (success = true ↔ inputValue Prod.snd cols ≤ inputValue Prod.fst cols) ∧
      (inputValue Prod.fst next = if success then inputValue Prod.fst cols - inputValue Prod.snd cols
        else inputValue Prod.fst cols) ∧ UpperFrame input output y ∧
      confines (DivisionRegion (remaining.length+higher.length+1) cols.length y) input.pos actions := by
  obtain ⟨middle, subActions, digits, carry, ran, cursor, width, written, carryWritten, equation, subSafe, frame⟩ :=
    subtraction_band_runs input 0 y cols ready.subtraction_ready
  let success := carry == 1
  let next := if success then digits.zip (cols.map Prod.snd) else cols
  obtain ⟨left, right⟩ := zip_projections cols digits width
  have nextLength : next.length = cols.length := by
    cases h : success <;> simp [next, h, width]
  have rightSame : next.map Prod.snd = cols.map Prod.snd := by
    cases h : success <;> simp [next, h, right]
  have preserved (u v : Int) (outside : ¬ (0 ≤ u ∧ y-1 ≤ v ∧ v ≤ y+4)) :
      InkDecimal.read middle u v = InkDecimal.read input u v := by
    apply frame
    · intro hit
      have ⟨hu,hv⟩ := Prod.mk.inj hit
      omega
    · simp only [InkSubtract.SweepWrites]
      omega
  have divRow (i : Nat) :
      InkDecimal.read middle i (y-2) = next[i]?.map (digitGlyph ∘ Prod.snd) := by
    rw [preserved _ _ (by omega), ready.divisor i]
    have atIndex := congrArg (fun row : List Digit => row[i]?) rightSame
    simp only [List.getElem?_map] at atIndex
    simpa only [Option.map_map] using congrArg (Option.map digitGlyph) atIndex.symm
  have row (i : Nat) (_ : i < next.length) :
      InkDecimal.read middle i (y+trialRow success) = next[i]?.map (digitGlyph ∘ Prod.fst) := by
    cases h : success with
    | false =>
      have source : InkDecimal.read middle i y = InkDecimal.read input i y := by
        apply frame
        · simp; omega
        · simp [InkSubtract.SweepWrites]
      simpa [trialRow, next, h, source] using ready.remainder i
    | true =>
      have atIndex := congrArg (fun row : List Digit => row[i]?) left
      simp only [List.getElem?_map] at atIndex
      have getDigit := congrArg (Option.map digitGlyph) atIndex
      have location : y+trialRow true = y-1 := by simp [trialRow,Int.sub_eq_add_neg]
      rw [location]
      simpa [next, h, Option.map_map] using (by simpa using written i : InkDecimal.read middle i (y-1) = digits[i]?.map digitGlyph).trans getDigit.symm
  have incoming : sample middle (offset 0 2) = some (carryGlyph carry) := by
    simpa [sample, shift, cursor, InkDecimal.read] using carryWritten
  obtain ⟨output, routeActions, routed, routeSafe, band, finalFrame, margin⟩ :=
    afterSubtraction_confined_runs middle y next remaining higher digit carry
      (by simpa [nextLength] using cursor) incoming row divRow
      ((preserved _ _ (by omega)).trans (ready.blank _ _ (by omega) (by unfold BandSlots; omega)))
      (fun i => (preserved _ _ (by omega)).trans (ready.unreadTrack i))
      (fun i => (preserved _ _ (by omega)).trans (ready.quotientTrack i))
      ((preserved _ _ (by omega)).trans (ready.blank _ _ (by omega) (by unfold BandSlots; omega)))
      (fun u v below => (preserved _ _ (by omega)).trans
        (ready.blank _ _ (by omega) (by unfold BandSlots; omega))) (remaining.length+higher.length+1) (by omega)
  have ⟨all, safe⟩ := confinedThen
    (region := DivisionRegion (remaining.length+higher.length+1) cols.length y) ran routed
    (confines_mono (fun (u,v) h => by simp only [DivisionRegion]; exact ⟨by omega,by simpa using h.2,Or.inl (by simpa using h.1)⟩) subSafe)
    (by simpa [nextLength] using routeSafe)
  let actions := subActions ++ routeActions
  have digitBound := InkSubtract.digitValue_lt digits
  rw [width] at digitBound
  obtain ⟨carryIff, diff⟩ := trial_carry_correct _ _ _ _ _ digitBound equation
  refine ⟨output, actions, next, success, all, band, nextLength, ?_, ?_, ?_, ?_, safe⟩
  · simp [inputValue_map, rightSame]
  · simpa [success] using carryIff
  · cases h : success with
    | false => simp [next,h]
    | true =>
      have one : carry = 1 := beq_iff_eq.mp h
      simpa [next, h, inputValue_map, left] using diff one


  · refine ⟨?_, ?_⟩
    · intro u v safe
      rw [finalFrame _ _ (by omega), preserved _ _ (by omega)]
    · intro v glyph high stored
      rw [← preserved _ _ (by omega)]
      exact margin v glyph high stored

theorem division_trial_runs (input : Board limits) (y : Int) (cols : Columns)
    (remaining higher : List Digit) (digit : Digit)
    (ready : Band input y cols remaining (digit :: higher) true) :
    ∃ (output : Board limits) (actions : List (Action limits)) (next : Columns) (success : Bool),
      Runs trial input (output,true) actions ∧
      Band output (y-7) next remaining (trialDigit success digit :: higher) success ∧
      next.length = cols.length ∧ inputValue Prod.snd next = inputValue Prod.snd cols ∧
      (success = true ↔ inputValue Prod.snd cols ≤ inputValue Prod.fst cols) ∧
      inputValue Prod.fst next = if success then inputValue Prod.fst cols - inputValue Prod.snd cols
        else inputValue Prod.fst cols := by
  obtain ⟨out, actions, next, success, ran, band, width, divisor, accepted, result, _⟩ :=
    division_trial_frame_runs input y cols remaining higher digit ready
  exact ⟨out, actions, next, success, ran, band, width, divisor, accepted, result⟩

theorem repeat_stop (sensor : Sensor limits) (body : Code limits)
    (input : Board limits) (off : sees input sensor = false) :
    ∃ actions, Runs (.sweep sensor body .stop) input (input,true) actions := by
  have ran : eval 2 (.sweep sensor body .stop) input = some ((input,true),[test sensor body]) := by
    simp [eval, off, bind, Option.bind, pure]
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  exact ⟨actions, ⟨2, _, labelled⟩⟩

theorem repeat_step (sensor : Sensor limits) (body : Code limits)
    {input middle output : Board limits}
    (seen : sees input sensor = true)
    (one : ∃ actions, Runs body input (middle,true) actions)
    (rest : ∃ actions, Runs (.sweep sensor body .stop) middle (output,true) actions) :
    ∃ actions, Runs (.sweep sensor body .stop) input (output,true) actions := by
  obtain ⟨oneActions, fuel₁, trace₁, ran⟩ := one
  obtain ⟨restActions, fuel₂, trace₂, later⟩ := rest
  let erase := fun result : (Board limits × Bool) × List (Action limits) ×
      SkillModel.Trace (Code limits) => (result.1, result.2.2)
  have firstEval := congrArg (Option.map erase) ran
  have restEval := congrArg (Option.map erase) later
  simp only [erase] at firstEval restEval
  rw [evaluate_forget] at firstEval restEval
  have prior := eval_stable (Nat.le_max_left fuel₁ fuel₂) firstEval
  have subsequent := eval_stable (Nat.le_max_right fuel₁ fuel₂) restEval
  let combined := test sensor body :: (inside sensor body trace₁ ++ resumeAt sensor body :: trace₂)
  have total : eval (max fuel₁ fuel₂ + 1) (.sweep sensor body .stop) input =
      some ((output,true),combined) := by
    simp [eval, seen, prior, subsequent, combined]
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp total
  exact ⟨actions, ⟨_, combined, labelled⟩⟩

/-- Filled remainder rows at the intervening seven-row band heads. -/
def Rungs (board : Board limits) (width : Nat) (low high : Int) : Prop :=
  ∃ steps : Nat, low = high - 7 * (steps : Int) ∧
    ∀ i ≤ steps, ∀ j < width, (board.ink ((j : Nat),high-7*(i : Int))).isSome

/-- Executing Ink preserves occupied cells, including old worksheet guides. -/
theorem runs_keeps {code : Code limits} {input output : Board limits} {actions : List (Action limits)}
    (ran : Runs code input (output,true) actions) (site : Site) :
    (input.ink site).isSome → (output.ink site).isSome := by
  obtain ⟨fuel, trace, execution⟩ := ran
  have evalRun := eval_iff_exists_actions.mpr ⟨actions, execution⟩
  intro filled
  obtain ⟨glyph, shown⟩ := Option.isSome_iff_exists.mp filled
  exact Option.isSome_iff_exists.mpr ⟨glyph, (eval_marks evalRun).1 site glyph shown⟩

private theorem Band.remainderOccupied {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool} (ready : Band board y columns digits quotient enabled)
    (j : Nat) (inside : j < columns.length) : (board.ink (j,y)).isSome := by
  simpa [InkDecimal.read, List.getElem?_eq_getElem inside] using
    congrArg Option.isSome (ready.remainder j)

private theorem Rungs.join {middle output : Board limits} {width : Nat} {bottom seam top : Int}
    (front : Rungs middle width seam top) (back : Rungs output width bottom seam)
    (keep : ∀ site, (middle.ink site).isSome → (output.ink site).isSome) :
    Rungs output width bottom top := by
  obtain ⟨a, seamEq, upper⟩ := front
  obtain ⟨b, bottomEq, lower⟩ := back
  refine ⟨a+b, by omega, ?_⟩
  intro i hi j inside
  by_cases early : i ≤ a
  · exact keep _ (upper i early j inside)
  · have address : top-7*(i : Int) = seam-7*((i-a : Nat) : Int) := by omega
    rw [address]
    exact lower (i-a) (by omega) j inside

/-- The left margin of every intervening divisor row stays empty, so a later
procedure may use it to relay the untouched dividend. -/
def RelayClear (board : Board limits) (bottom top : Int) : Prop :=
  ∀ i : Nat, bottom ≤ top-7*(i : Int) → ∀ u : Int, u < 0 →
    InkDecimal.read board u (top-7*(i : Int)-2) = none

private theorem Band.marginBlank {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool} (ready : Band board y columns digits quotient enabled)
    (u : Int) (left : u < 0) : InkDecimal.read board u (y-2) = none :=
  ready.blank _ _ (by omega) (by unfold BandSlots; omega)

private theorem RelayClear.singleton {board : Board limits} {y : Int} {columns : Columns}
    {digits quotient : List Digit} {enabled : Bool} (ready : Band board y columns digits quotient enabled) :
    RelayClear board y y := by
  intro i hi u left
  have zero : i = 0 := by omega
  simpa [zero] using ready.marginBlank u left

private theorem RelayClear.join {input middle output : Board limits} {width : Nat} {bottom seam top : Int}
    (_ : UpperFrame input middle top) (keep : UpperFrame middle output seam)
    (rungs : Rungs middle width seam top)
    (earlier : RelayClear middle seam top) (later : RelayClear output bottom seam) :
    RelayClear output bottom top := by
  obtain ⟨steps, address, _⟩ := rungs
  intro i traversed u left
  by_cases above : i ≤ steps
  · rw [keep.above _ _ (.inr ⟨left, by omega⟩)]
    exact earlier i (by omega) u left
  · have coincides : top-7*(i : Int)-2 = seam-7*((i-steps : Nat) : Int)-2 := by omega
    rw [coincides]
    exact later (i-steps) (by omega) u left

private theorem RelayClear.one {input output : Board limits} {y : Int}
    {cols₁ cols₂ : Columns} {digits₁ digits₂ quotient₁ quotient₂ : List Digit} {enabled₁ enabled₂ : Bool}
    (start : Band input y cols₁ digits₁ quotient₁ enabled₁)
    (finish : Band output (y-7) cols₂ digits₂ quotient₂ enabled₂)
    (keep : UpperFrame input output y) :
    RelayClear output (y-7) y := by
  intro i inside u left
  have values : i = 0 ∨ i = 1 := by omega
  rcases values with rfl | rfl
  · simpa using (keep.above u (y-2) (.inr ⟨left, by omega⟩)).trans (start.marginBlank u left)
  · simpa using finish.marginBlank u left

private theorem DivisionRegion.widen {left right : Nat} {low high : Int}
    (below : low ≤ high) (site : Site) :
    DivisionRegion left right low site → DivisionRegion left right high site := by
  intro ⟨lo,hi,h⟩
  exact ⟨lo,hi,h.elim Or.inl (fun p => Or.inr (by omega))⟩

private theorem flagInRegion {input : Board limits} {y : Int} {left right : Nat}
    (cursor : input.pos = (0,y)) :
    DivisionRegion left right y (shift input.pos (sensorPort (.occupied flag)).val) := by
  simp [DivisionRegion, cursor, sensorPort, flag, shift, offset]
  omega

private theorem unreadInRegion {input : Board limits} {y : Int} {left right : Nat}
    (cursor : input.pos = (0,y)) :
    DivisionRegion left right y (shift input.pos (sensorPort (.occupied unread)).val) := by
  simp [DivisionRegion, cursor, sensorPort, unread, shift, offset]
  omega

/-- One quotient digit is normalized by successful trials followed by one failed trial.
The intermediate quotient digit stays below ten and the remainder strictly decreases on success. -/
theorem normalize_workspace_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits higher : List Digit) (digit : Digit) (subtotal : Nat)
    (ready : Band input y columns digits (digit :: higher) true)
    (positive : 0 < inputValue Prod.snd columns)
    (bound : subtotal < 10 * inputValue Prod.snd columns)
    (invariant : subtotal = digit.val * inputValue Prod.snd columns + inputValue Prod.fst columns) :
    ∃ output actions level next resultDigit,
      Runs (.sweep (.occupied flag) trial .stop) input (output,true) actions ∧
      Band output level next digits (resultDigit :: higher) false ∧ level < y ∧
      next.length = columns.length ∧ inputValue Prod.snd next = inputValue Prod.snd columns ∧
      subtotal = resultDigit.val * inputValue Prod.snd next + inputValue Prod.fst next ∧
      inputValue Prod.fst next < inputValue Prod.snd next ∧ Rungs output columns.length level y ∧ UpperFrame input output y ∧ RelayClear output level y ∧
      confines (DivisionRegion (digits.length+higher.length+1) columns.length y) input.pos actions := by
  obtain ⟨middle, actions, next, success, stepped, nextBand, width, divisor, accepted, remainder, frame, trialSafe⟩ :=
    division_trial_frame_runs input y columns digits higher digit ready
  have one : Rungs middle columns.length (y-7) y := by
    refine ⟨1, by omega, ?_⟩
    intro i hi j inside
    by_cases h : i = 1
    · subst i
      simpa [width] using (nextBand.remainderOccupied j (by omega))
    · have iz : i = 0 := by omega
      subst i
      simpa using runs_keeps stepped _ (ready.remainderOccupied j inside)
  cases success with
  | false =>
    have disabled := nextBand.sees_flag
    let region := DivisionRegion (digits.length+higher.length+1) columns.length y
    have finalGuard : region (shift middle.pos (sensorPort (.occupied flag)).val) :=
      DivisionRegion.widen (by omega) _ (flagInRegion nextBand.cursor)
    obtain ⟨tail, stopped, tailSafe⟩ := confinedStop region (.occupied flag) trial middle disabled finalGuard
    obtain ⟨outputActions, ended, safe⟩ := confinedStep region (.occupied flag) trial ready.sees_flag
      (flagInRegion ready.cursor) stepped stopped trialSafe tailSafe
    refine ⟨middle, outputActions, y-7, next, digit, ended, nextBand, by omega, width, divisor, ?_, ?_, one, frame, RelayClear.one ready nextBand frame, safe⟩
    · simpa [divisor, remainder] using invariant
    · have done : ¬ inputValue Prod.snd columns ≤ inputValue Prod.fst columns := by
        simpa using accepted.symm
      simp [divisor, remainder, Nat.lt_of_not_ge done]
  | true =>
    have succeeds := accepted.mp rfl
    obtain ⟨digitBound, nextInvariant, decreases⟩ :=
      successful_trial _ _ _ _ bound invariant succeeds
    have nextDigit : (trialDigit true digit).val = digit.val + 1 := Nat.mod_eq_of_lt digitBound
    have equation : subtotal = (trialDigit true digit).val * inputValue Prod.snd next +
        inputValue Prod.fst next := by
      simpa [nextDigit, divisor, remainder] using nextInvariant
    obtain ⟨output, tail, level, final, answer, ran, finalBand, below, finalWidth, finalDivisor, value, small, rungs, finalFrame, clear, tailSafe⟩ :=
      normalize_workspace_runs middle (y-7) next digits higher (trialDigit true digit) subtotal nextBand
        (by simpa [divisor] using positive) (by simpa [divisor] using bound) equation
    let region := DivisionRegion (digits.length+higher.length+1) columns.length y
    have widened : confines region middle.pos tail := by
      apply confines_mono (DivisionRegion.widen (by omega : y-7 ≤ y))
      simpa [width] using tailSafe
    obtain ⟨allActions, total, safe⟩ := confinedStep region (.occupied flag) trial ready.sees_flag
      (flagInRegion ready.cursor) stepped ran trialSafe widened
    exact ⟨output, allActions, level, final, answer, total, finalBand, by omega,
      finalWidth.trans width, finalDivisor.trans divisor, value, small,
      one.join (by simpa [width] using rungs) (runs_keeps ran),
      frame.trans (by omega) finalFrame, RelayClear.join frame finalFrame one (RelayClear.one ready nextBand frame) clear, safe⟩
termination_by inputValue Prod.fst columns
decreasing_by simpa [remainder] using decreases


/-- Process one digit, preserving Euclidean division of the processed dividend. -/
theorem quotientDigit_workspace_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (digit : Digit) (processed : Nat)
    (ready : Band input y columns (digit :: digits) quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions level next resultDigit, Runs quotientDigit input (output,true) actions ∧
      Band output level next digits (resultDigit :: quotient) false ∧ level < y ∧
      next.length = columns.length ∧ inputValue Prod.snd next = inputValue Prod.snd columns ∧
      digit.val + 10 * processed = InkBand.digitValue (resultDigit :: quotient) * inputValue Prod.snd next +
        inputValue Prod.fst next ∧ inputValue Prod.fst next < inputValue Prod.snd next ∧
      Rungs output columns.length level y ∧ UpperFrame input output y ∧ RelayClear output level y ∧
      confines (DivisionRegion (digits.length+quotient.length+1) columns.length y) input.pos actions ∧
      (∀ u v, y-3 < v → output.ink (u,v) = input.ink (u,v)) := by
  have widthPositive : 0 < columns.length := by
    cases columns <;> simp_all [inputValue]
  obtain ⟨middle, first, brought, bringSafe, newBand, preserved, margin⟩ :=
    bringDown_confined_runs input y columns digit digits quotient widthPositive ready
      (digits.length+quotient.length+1) (by omega)
  let subtotal := digit.val + 10 * inputValue Prod.fst columns
  have bound : subtotal < 10 * inputValue Prod.snd columns := bring_down_bound _ _ _ small
  have rem : inputValue Prod.fst (bringColumns digit columns) = subtotal :=
    bringColumns_remainder _ _ (Nat.lt_of_lt_of_le bound fits)
  have div : inputValue Prod.snd (bringColumns digit columns) = inputValue Prod.snd columns :=
    bringColumns_divisor _ _
  obtain ⟨output, tail, level, next, resultDigit, normalized, final, lower, length, same, eq, remains, rungs, finalFrame, clear, normSafe⟩ :=
    normalize_workspace_runs middle (y-7) (bringColumns digit columns) digits quotient 0 subtotal newBand
      (by simpa [div] using positive) (by simpa [div] using bound) (by simp [rem])
  let region := DivisionRegion (digits.length+quotient.length+1) columns.length y
  have widened : confines region middle.pos tail := by
    apply confines_mono (DivisionRegion.widen (by omega : y-7 ≤ y))
    simpa [bringColumns_length] using normSafe
  have ⟨ran, safe⟩ := confinedThen brought normalized bringSafe widened
  let actions := first ++ tail
  have value := extend_prefix processed (InkBand.digitValue quotient) (inputValue Prod.fst columns)
    (inputValue Prod.snd next) digit.val resultDigit.val (inputValue Prod.fst next)
    (by simpa [same, div] using invariant) eq remains
  have one : Rungs middle columns.length (y-7) y := by
    refine ⟨1, by omega, ?_⟩
    intro i hi j inside
    by_cases h : i = 1
    · subst i
      simpa [bringColumns_length] using (newBand.remainderOccupied j (by simpa [bringColumns_length] using inside))
    · have iz : i = 0 := by omega
      subst i
      simpa using runs_keeps brought _ (ready.remainderOccupied j inside)
  have frame : UpperFrame input middle y := ⟨fun u v safe => preserved u v (by omega), margin⟩
  refine ⟨output, actions, level, next, resultDigit, ran, final, by omega,
    length.trans (bringColumns_length _ _), same.trans div, ?_, remains,
    one.join (by simpa [bringColumns_length] using rungs) (runs_keeps normalized),
    frame.trans (by omega) finalFrame, RelayClear.join frame finalFrame one (RelayClear.one ready newBand frame) clear, safe, ?_⟩
  · simpa [InkBand.digitValue] using value.1
  · intro u v hi
    exact (finalFrame.above u v (Or.inl (by omega))).trans (preserved u v hi)

/-- Continue division on a loaded band. The same fixed kernel handles the initial
display and bands prepared by other Ink procedures. -/
theorem accumulate_confined_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (processed : Nat)
    (ready : Band input y columns digits quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions level next result,
      Runs accumulate input (output,true) actions ∧ Band output level next [] result false ∧
      level ≤ y ∧ (digits ≠ [] → level < y) ∧
      next.length = columns.length ∧ result.length = quotient.length + digits.length ∧
      inputValue Prod.snd next = inputValue Prod.snd columns ∧
      digits.foldl (fun value digit => digit.val + 10 * value) processed =
        InkBand.digitValue result * inputValue Prod.snd next + inputValue Prod.fst next ∧
      inputValue Prod.fst next < inputValue Prod.snd next ∧ Rungs output columns.length level y ∧ UpperFrame input output y ∧ RelayClear output level y ∧ level + digits.length ≤ y ∧
      confines (DivisionRegion (digits.length+quotient.length) columns.length y) input.pos actions ∧
      (∀ u v, y-3 < v → output.ink (u,v) = input.ink (u,v)) := by
  cases digits with
  | nil =>
    have off : sees input (.occupied unread) = false := ready.sees_unread
    obtain ⟨actions, ran, safe⟩ := confinedStop
      (DivisionRegion (([] : List Digit).length+quotient.length) columns.length y)
      (.occupied unread) quotientDigit input off (unreadInRegion ready.cursor)
    exact ⟨input, actions, y, columns, quotient, ran, ready, (by omega), by simp, rfl,
      by simp, rfl, invariant, small, ⟨0, by simp, fun i hi j inside => by
        have iz : i = 0 := by omega
        subst i
        simpa using ready.remainderOccupied j inside⟩, ⟨fun _ _ _ => rfl, fun _ _ _ seen => seen⟩, RelayClear.singleton ready, by simp, safe, fun _ _ _ => rfl⟩
  | cons digit digits =>
    obtain ⟨middle, first, level, next, resultDigit, ran, newBand, lower, length, same, eq, remains, upper, upperFrame, upperClear, stepSafe, firstHead⟩ :=
      quotientDigit_workspace_runs input y columns digits quotient digit processed ready positive fits small invariant
    obtain ⟨output, tail, lastLevel, lastColumns, result, rest, finalBand, lastBelow, _, finalWidth,
      resultWidth, sameDivisor, value, finalRem, lowerRungs, lowerFrame, lowerClear, travels, restSafe, tailHead⟩ :=
      accumulate_confined_runs middle level next digits (resultDigit :: quotient) (digit.val+10*processed) newBand
        (by simpa [same] using positive) (by simpa [length,same] using fits) remains eq
    let region := DivisionRegion ((digit::digits).length+quotient.length) columns.length y
    have arithmetic : digits.length+(resultDigit::quotient).length = (digit::digits).length+quotient.length := by
      simp
      omega
    have widened : confines region middle.pos tail :=
      confines_mono (DivisionRegion.widen (by omega : level ≤ y))
        (by rw [length, arithmetic] at restSafe; exact restSafe)
    have firstSafe : confines region input.pos first := by
      simpa [region, Nat.succ_add] using stepSafe
    obtain ⟨actions, total, safe⟩ := confinedStep region (.occupied unread) quotientDigit ready.sees_unread
      (unreadInRegion ready.cursor) ran rest firstSafe widened
    refine ⟨output, actions, lastLevel, lastColumns, result, total, finalBand, by omega, by omega,
      finalWidth.trans length, ?_, sameDivisor.trans same, value, finalRem,
      upper.join (by simpa [length] using lowerRungs) (runs_keeps rest),
      upperFrame.trans (by omega) lowerFrame, RelayClear.join upperFrame lowerFrame upper upperClear lowerClear, by simp; omega, safe, ?_⟩
    · simp at resultWidth ⊢
      omega
    · intro u v hi
      exact (tailHead _ _ (by omega)).trans (firstHead _ _ hi)
termination_by digits.length


theorem accumulate_workspace_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (processed : Nat)
    (ready : Band input y columns digits quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions level next result,
      Runs accumulate input (output,true) actions ∧ Band output level next [] result false ∧
      level ≤ y ∧ (digits ≠ [] → level < y) ∧
      next.length = columns.length ∧ result.length = quotient.length + digits.length ∧
      inputValue Prod.snd next = inputValue Prod.snd columns ∧
      digits.foldl (fun value digit => digit.val + 10 * value) processed =
        InkBand.digitValue result * inputValue Prod.snd next + inputValue Prod.fst next ∧
      inputValue Prod.fst next < inputValue Prod.snd next ∧ Rungs output columns.length level y ∧ UpperFrame input output y ∧ RelayClear output level y ∧ level + digits.length ≤ y := by
  obtain ⟨out, actions, level, next, result, ran, band, below, strict, width, count,
      divisor, value, remainder, rungs, frame, relay, distance, _, _⟩ :=
    accumulate_confined_runs input y columns digits quotient processed ready positive fits small invariant
  exact ⟨out, actions, level, next, result, ran, band, below, strict, width, count,
    divisor, value, remainder, rungs, frame, relay, distance⟩

theorem accumulate_rungs_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (processed : Nat)
    (ready : Band input y columns digits quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions level next result,
      Runs accumulate input (output,true) actions ∧ Band output level next [] result false ∧
      level ≤ y ∧ (digits ≠ [] → level < y) ∧
      next.length = columns.length ∧ result.length = quotient.length + digits.length ∧
      inputValue Prod.snd next = inputValue Prod.snd columns ∧
      digits.foldl (fun value digit => digit.val + 10 * value) processed =
        InkBand.digitValue result * inputValue Prod.snd next + inputValue Prod.fst next ∧
      inputValue Prod.fst next < inputValue Prod.snd next ∧ Rungs output columns.length level y := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, rungs, _, _, _⟩ := accumulate_workspace_runs input y columns digits quotient processed ready positive fits small invariant
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, rungs⟩

theorem normalize_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits higher : List Digit) (digit : Digit) (subtotal : Nat)
    (ready : Band input y columns digits (digit :: higher) true)
    (positive : 0 < inputValue Prod.snd columns)
    (bound : subtotal < 10 * inputValue Prod.snd columns)
    (invariant : subtotal = digit.val * inputValue Prod.snd columns + inputValue Prod.fst columns) :
    ∃ output actions level next resultDigit,
      Runs (.sweep (.occupied flag) trial .stop) input (output,true) actions ∧
      Band output level next digits (resultDigit :: higher) false ∧ level < y ∧
      next.length = columns.length ∧ inputValue Prod.snd next = inputValue Prod.snd columns ∧
      subtotal = resultDigit.val * inputValue Prod.snd next + inputValue Prod.fst next ∧
      inputValue Prod.fst next < inputValue Prod.snd next := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, _, _, _⟩ :=
    normalize_workspace_runs input y columns digits higher digit subtotal ready positive bound invariant
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩

theorem quotientDigit_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (digit : Digit) (processed : Nat)
    (ready : Band input y columns (digit :: digits) quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions level next resultDigit, Runs quotientDigit input (output,true) actions ∧
      Band output level next digits (resultDigit :: quotient) false ∧ level < y ∧
      next.length = columns.length ∧ inputValue Prod.snd next = inputValue Prod.snd columns ∧
      digit.val + 10 * processed = InkBand.digitValue (resultDigit :: quotient) * inputValue Prod.snd next +
        inputValue Prod.fst next ∧ inputValue Prod.fst next < inputValue Prod.snd next := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, _, _, _⟩ :=
    quotientDigit_workspace_runs input y columns digits quotient digit processed ready positive fits small invariant
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩

theorem accumulate_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (processed : Nat)
    (ready : Band input y columns digits quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions level next result,
      Runs accumulate input (output,true) actions ∧ Band output level next [] result false ∧
      level ≤ y ∧ (digits ≠ [] → level < y) ∧
      next.length = columns.length ∧ result.length = quotient.length + digits.length ∧
      inputValue Prod.snd next = inputValue Prod.snd columns ∧
      digits.foldl (fun value digit => digit.val + 10 * value) processed =
        InkBand.digitValue result * inputValue Prod.snd next + inputValue Prod.fst next ∧
      inputValue Prod.fst next < inputValue Prod.snd next := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, _⟩ :=
    accumulate_rungs_runs input y columns digits quotient processed ready positive fits small invariant
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩

/-- The complete division program accesses the same bounded strip as its kernel. -/
theorem program_confined_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits quotient : List Digit) (processed : Nat)
    (ready : Band input y columns digits quotient false)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (small : inputValue Prod.fst columns < inputValue Prod.snd columns)
    (invariant : processed = InkBand.digitValue quotient * inputValue Prod.snd columns +
      inputValue Prod.fst columns) :
    ∃ output actions, Runs program input (output,true) actions ∧
      confines (DivisionRegion (digits.length+quotient.length) columns.length y) input.pos actions := by
  obtain ⟨last, front, level, final, result, ran, band, below, _, width, _, _, _, _, _, _, _, _, safe, _⟩ :=
    accumulate_confined_runs input y columns digits quotient processed ready positive fits small invariant
  let region := DivisionRegion (digits.length+quotient.length) columns.length y
  obtain ⟨output, tail, scanned, tailSafe, _, _⟩ :=
    band.scanRight_confined_runs region (fun u lo hi =>
      ⟨by omega,by omega,Or.inl lo⟩)
  exact ⟨output, front ++ tail, confinedThen ran scanned safe tailSafe⟩

private theorem dividend_nonempty (input : DivmodInput) : 0 < (dividendDigits input).length := by
  simp only [dividendDigits, List.length_reverse, List.length_map]
  rw [decimalColumns]
  split <;> simp

private theorem initial_width (input : DivmodInput) :
    (initialColumns input).length =
      max (dividendDigits input).length (decimalColumns 0 input.2.val).length + 1 := by
  simp [initialColumns]
  omega

private theorem initial_values (input : DivmodInput) :
    inputValue Prod.fst (initialColumns input) = 0 ∧
      inputValue Prod.snd (initialColumns input) = input.2.val := by
  let denDigits := (decimalColumns 0 input.2.val).map Prod.snd
  have leftZero (digits : List Digit) :
      inputValue Prod.fst (digits.map (fun d => (0,d))) = 0 := by
    induction digits <;> simp_all [inputValue]
  have trailingZero (digits : List Digit) (count : Nat) :
      InkBand.digitValue (digits ++ List.replicate count 0) = InkBand.digitValue digits := by
    induction digits with
    | nil =>
      induction count <;> simp_all [List.replicate_succ, InkBand.digitValue]
    | cons head tail ih => simp [InkBand.digitValue, ih]
  constructor
  · exact leftZero _
  · rw [inputValue_map]
    simp [initialColumns, List.map_map, Function.comp_def, trailingZero]
    rw [← inputValue_map]
    exact (decimalColumns_values 0 input.2.val).2

private theorem initial_fits (input : DivmodInput) :
    10 * input.2.val ≤ 10 ^ (initialColumns input).length := by
  have bound := InkSubtract.digitValue_lt ((decimalColumns 0 input.2.val).map Prod.snd)
  rw [← inputValue_map, (decimalColumns_values 0 input.2.val).2, List.length_map] at bound
  rw [initial_width, Nat.pow_succ, Nat.mul_comm]
  apply Nat.mul_le_mul_right 10
  exact Nat.le_trans (Nat.le_of_lt bound)
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

/-- On the printed worksheet, all division accesses stay in its working region. -/
theorem display_confined_runs (input : DivmodInput) :
    ∃ output actions, Runs program (display input) (output,true) actions ∧
      confines (DivisionRegion (dividendDigits input).length (initialColumns input).length 0)
        (display input).pos actions := by
  obtain ⟨zero, den⟩ := initial_values input
  have positive := input.2.property
  simpa using program_confined_runs (display input) 0 (initialColumns input)
    (dividendDigits input) [] 0 (display_band input) (by simpa [den] using positive)
    (by simpa [den] using initial_fits input) (by simp [zero,den,positive])
    (by simp [zero,InkBand.digitValue])

/-- The standalone program completes on every admitted input, with all result digits
physically written and the divisor retained beside them. -/
theorem display_runs (input : DivmodInput) :
    ∃ band output actions level columns quotient,
      Runs program (display input) (output,true) actions ∧
      Band band level columns [] quotient false ∧
      output.pos = ((columns.length : Int),level) ∧ output.ink = band.ink ∧
      level < 0 ∧ 0 < quotient.length ∧ quotient.length ≤ columns.length ∧
      inputValue Prod.snd columns = input.2.val ∧
      divmodCorrect input (InkBand.digitValue quotient,inputValue Prod.fst columns) := by
  obtain ⟨zero, den⟩ := initial_values input
  have positive := input.2.property
  obtain ⟨band, first, level, columns, quotient, ran, ready, _, lower, width, quotientWidth,
      divisor, value, remainder⟩ :=
    accumulate_runs (display input) 0 (initialColumns input) (dividendDigits input) [] 0
      (display_band input) (by simpa [den] using positive)
      (by simpa [den] using initial_fits input) (by simp [zero,den,positive])
      (by simp [zero,InkBand.digitValue])
  obtain ⟨output, last, scan, cursor, ink⟩ := ready.scanRight_runs
  obtain ⟨actions, execution⟩ := InkBand.runs_then ⟨first,ran⟩ ⟨last,scan⟩
  have nonempty := dividend_nonempty input
  have foldValue : (dividendDigits input).foldl (fun value digit => digit.val + 10*value) 0 =
      input.1 := by
    rw [fold_big_endian]
    simp [dividendDigits, ← inputValue_map, (decimalColumns_values input.1 0).1]
  have same := divisor.trans den
  refine ⟨band, output, actions, level, columns, quotient, execution, ready, cursor, ink,
    lower (by intro empty; rw [empty] at nonempty; simp at nonempty), ?_, ?_, same, ?_, ?_⟩
  · simpa [quotientWidth] using nonempty
  · rw [quotientWidth, List.length_nil, Nat.zero_add, width, initial_width]
    exact Nat.le_succ_of_le (Nat.le_max_left _ _)
  · simpa [foldValue, same] using value
  · simpa [same] using remainder

/-- Long division solves the frozen divmod contract at every decimal width. -/
theorem solves_divmod (input : DivmodInput) :
    ∃ output actions answer, Runs program (display input) (output,true) actions ∧
      readout output = some answer ∧ divmodCorrect input answer := by
  obtain ⟨band, output, actions, y, columns, quotient, ran, ready, cursor, ink, below,
    nonempty, fits, _, correct⟩ := display_runs input
  exact ⟨output, actions, _, ran, band_readout band output y columns quotient ready cursor ink
    below nonempty fits, correct⟩

/-- Converting an improper fraction uses exactly the same execution as divmod. -/
theorem solves_improper_to_mixed (input : ImproperInput) :
    ∃ output actions answer, Runs program (displayImproper input) (output,true) actions ∧
      readoutMixed output = some answer ∧ improperToMixedCorrect input answer := by
  obtain ⟨band, output, actions, y, columns, quotient, ran, ready, cursor, ink, below,
    nonempty, fits, denominator, equation, remainder⟩ := display_runs (asDivisionInput input)
  change input.val.num = InkBand.digitValue quotient * input.val.den + inputValue Prod.fst columns at equation
  change inputValue Prod.snd columns = input.val.den at denominator
  have whole : 0 < InkBand.digitValue quotient := by
    have enough := input.property.2
    have small : inputValue Prod.fst columns < input.val.den := remainder
    by_cases zero : InkBand.digitValue quotient = 0
    · simp [zero] at equation
      omega
    · omega
  have den : 2 ≤ inputValue Prod.snd columns := denominator.symm ▸ input.property.1
  have rem : inputValue Prod.fst columns < inputValue Prod.snd columns :=
    denominator.symm ▸ remainder
  exact ⟨output, actions, _, ran,
    band_readoutMixed band output y columns quotient ready cursor ink below nonempty fits whole den rem,
    denominator, by simpa [denominator] using equation⟩

end Grade4.InkDivide
